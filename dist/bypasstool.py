from __future__ import annotations

import os
import sys

# ---------------------------------------------------------------------------
# Страховки от повторных запусков — до тяжёлых импортов и до любого GUI.
# ---------------------------------------------------------------------------
_CHILD_FLAG = "WINWS2_CHILD_PROCESS"
IS_FROZEN = bool(getattr(sys, "frozen", False))
APP_TITLE = "bypass tool 2.2.85 stable"
_MUTEX_NAME = "WinWS2_ControlPanel_SingleInstance"

if os.environ.get(_CHILD_FLAG) == "1":
    sys.exit(0)

if IS_FROZEN and any(a in ("-m", "-c", "-V", "--version", "-h", "--help") for a in sys.argv[1:]):
    sys.exit(0)

import ctypes
import importlib
import json
import math
import random
import secrets
import shlex
import subprocess
import threading
import time
import tkinter as tk
import tkinter.font as tkfont
import urllib.request
from pathlib import Path
from tkinter import colorchooser, filedialog, messagebox
from typing import Callable, Optional

try:
    import customtkinter as ctk
except ImportError:
    _root = tk.Tk()
    _root.withdraw()
    messagebox.showerror(
        "Не найдена библиотека",
        "Для запуска требуется customtkinter.\n\nУстановите её командой:\npip install customtkinter",
    )
    sys.exit(1)

ctk.set_appearance_mode("dark")

try:
    import qrcode
    QR_LIB_AVAILABLE = True
except Exception:
    qrcode = None
    QR_LIB_AVAILABLE = False

try:
    from PIL import Image
    PIL_AVAILABLE = True
except Exception:
    Image = None
    PIL_AVAILABLE = False


# ===========================================================================
# ВСТРОЕННЫЙ ГЕНЕРАТОР QR (без внешних библиотек)
# Byte mode, уровень коррекции L, версии 1..10 (до 271 байта).
# ===========================================================================
_QR_EXP = [0] * 512
_QR_LOG = [0] * 256


def _qr_init_tables() -> None:
    x = 1
    for i in range(255):
        _QR_EXP[i] = x
        _QR_LOG[x] = i
        x <<= 1
        if x & 0x100:
            x ^= 0x11D
    for i in range(255, 512):
        _QR_EXP[i] = _QR_EXP[i - 255]


_qr_init_tables()


def _qr_mul(a: int, b: int) -> int:
    if a == 0 or b == 0:
        return 0
    return _QR_EXP[_QR_LOG[a] + _QR_LOG[b]]


def _qr_gen_poly(degree: int) -> list[int]:
    gen = [1]
    for i in range(degree):
        nxt = [0] * (len(gen) + 1)
        for j, c in enumerate(gen):
            nxt[j] ^= c
            nxt[j + 1] ^= _qr_mul(c, _QR_EXP[i])
        gen = nxt
    return gen


def _qr_ecc(data: list[int], degree: int) -> list[int]:
    gen = _qr_gen_poly(degree)[1:]
    res = [0] * degree
    for b in data:
        factor = b ^ res[0]
        res = res[1:] + [0]
        for j in range(degree):
            res[j] ^= _qr_mul(gen[j], factor)
    return res


_QR_BLOCKS_L: dict[int, tuple[int, list[tuple[int, int]]]] = {
    1: (7, [(1, 19)]),
    2: (10, [(1, 34)]),
    3: (15, [(1, 55)]),
    4: (20, [(1, 80)]),
    5: (26, [(1, 108)]),
    6: (18, [(2, 68)]),
    7: (20, [(2, 78)]),
    8: (24, [(2, 97)]),
    9: (30, [(2, 116)]),
    10: (18, [(2, 68), (2, 69)]),
}

_QR_ALIGN: dict[int, list[int]] = {
    1: [], 2: [6, 18], 3: [6, 22], 4: [6, 26], 5: [6, 30],
    6: [6, 34], 7: [6, 22, 38], 8: [6, 24, 42], 9: [6, 26, 46], 10: [6, 28, 50],
}


def _qr_penalty(mod: list[list[bool]], size: int) -> int:
    score = 0
    cols = [list(c) for c in zip(*mod)]
    for line in list(mod) + cols:
        run = 1
        for i in range(1, size):
            if line[i] == line[i - 1]:
                run += 1
            else:
                if run >= 5:
                    score += 3 + (run - 5)
                run = 1
        if run >= 5:
            score += 3 + (run - 5)
    for y in range(size - 1):
        for x in range(size - 1):
            c = mod[y][x]
            if c == mod[y][x + 1] == mod[y + 1][x] == mod[y + 1][x + 1]:
                score += 3
    lines = ["".join("1" if v else "0" for v in row) for row in mod]
    lines += ["".join("1" if v else "0" for v in col) for col in zip(*mod)]
    for s in lines:
        for pat in ("10111010000", "00001011101"):
            start = 0
            while True:
                k = s.find(pat, start)
                if k < 0:
                    break
                score += 40
                start = k + 1
    dark = sum(1 for row in mod for v in row if v)
    percent = dark * 100 // (size * size)
    score += (abs(percent - 50) // 5) * 10
    return score


def _qr_mask_cond(m: int, x: int, y: int) -> bool:
    if m == 0:
        return (x + y) % 2 == 0
    if m == 1:
        return y % 2 == 0
    if m == 2:
        return x % 3 == 0
    if m == 3:
        return (x + y) % 3 == 0
    if m == 4:
        return (y // 2 + x // 3) % 2 == 0
    if m == 5:
        return (x * y) % 2 + (x * y) % 3 == 0
    if m == 6:
        return ((x * y) % 2 + (x * y) % 3) % 2 == 0
    return ((x + y) % 2 + (x * y) % 3) % 2 == 0


def _qr_build_matrix(version: int, codewords: list[int]) -> list[list[bool]]:
    size = version * 4 + 17
    mod = [[False] * size for _ in range(size)]
    func = [[False] * size for _ in range(size)]

    def setf(x: int, y: int, val: bool) -> None:
        mod[y][x] = bool(val)
        func[y][x] = True

    for cx, cy in ((3, 3), (size - 4, 3), (3, size - 4)):
        for dy in range(-4, 5):
            for dx in range(-4, 5):
                x, y = cx + dx, cy + dy
                if 0 <= x < size and 0 <= y < size:
                    d = max(abs(dx), abs(dy))
                    setf(x, y, d != 2 and d != 4)

    for i in range(size):
        setf(6, i, i % 2 == 0)
        setf(i, 6, i % 2 == 0)

    centers = _QR_ALIGN[version]
    for cy in centers:
        for cx in centers:
            if (cx, cy) in ((6, 6), (6, size - 7), (size - 7, 6)):
                continue
            for dy in range(-2, 3):
                for dx in range(-2, 3):
                    setf(cx + dx, cy + dy, max(abs(dx), abs(dy)) != 1)

    def draw_format(mask: int) -> None:
        data = (1 << 3) | mask
        rem = data
        for _ in range(10):
            rem = (rem << 1) ^ ((rem >> 9) * 0x537)
        bits = ((data << 10) | rem) ^ 0x5412

        def bit(i: int) -> bool:
            return ((bits >> i) & 1) != 0

        for i in range(6):
            setf(8, i, bit(i))
        setf(8, 7, bit(6))
        setf(8, 8, bit(7))
        setf(7, 8, bit(8))
        for i in range(9, 15):
            setf(14 - i, 8, bit(i))
        for i in range(8):
            setf(size - 1 - i, 8, bit(i))
        for i in range(8, 15):
            setf(8, size - 15 + i, bit(i))
        setf(8, size - 8, True)

    draw_format(0)

    if version >= 7:
        rem = version
        for _ in range(12):
            rem = (rem << 1) ^ ((rem >> 11) * 0x1F25)
        vbits = (version << 12) | rem
        for i in range(18):
            b = ((vbits >> i) & 1) != 0
            a, c = size - 11 + i % 3, i // 3
            setf(a, c, b)
            setf(c, a, b)

    i = 0
    total_bits = len(codewords) * 8
    for right in range(size - 1, 0, -2):
        if right <= 6:
            right -= 1
        for vert in range(size):
            for j in range(2):
                x = right - j
                upward = ((right + 1) & 2) == 0
                y = (size - 1 - vert) if upward else vert
                if not func[y][x] and i < total_bits:
                    mod[y][x] = ((codewords[i >> 3] >> (7 - (i & 7))) & 1) != 0
                    i += 1

    def apply_mask(m: int) -> None:
        for y in range(size):
            for x in range(size):
                if not func[y][x] and _qr_mask_cond(m, x, y):
                    mod[y][x] = not mod[y][x]

    best_mask, best_score = 0, None
    for m in range(8):
        apply_mask(m)
        draw_format(m)
        score = _qr_penalty(mod, size)
        if best_score is None or score < best_score:
            best_mask, best_score = m, score
        apply_mask(m)
    apply_mask(best_mask)
    draw_format(best_mask)
    return mod


def qr_matrix_builtin(data: str) -> list[list[bool]]:
    payload = data.encode("utf-8")
    version = None
    for v in range(1, 11):
        _ec, groups = _QR_BLOCKS_L[v]
        cap = sum(n * d for n, d in groups)
        cc_bits = 8 if v <= 9 else 16
        if 4 + cc_bits + len(payload) * 8 <= cap * 8:
            version = v
            break
    if version is None:
        raise ValueError("Строка слишком длинная для встроенного QR (максимум 271 байт).")

    ec_len, groups = _QR_BLOCKS_L[version]
    total_data = sum(n * d for n, d in groups)
    cc_bits = 8 if version <= 9 else 16

    bits: list[int] = []

    def put_bits(val: int, n: int) -> None:
        for k in range(n - 1, -1, -1):
            bits.append((val >> k) & 1)

    put_bits(0b0100, 4)
    put_bits(len(payload), cc_bits)
    for b in payload:
        put_bits(b, 8)
    for _ in range(min(4, total_data * 8 - len(bits))):
        bits.append(0)
    while len(bits) % 8:
        bits.append(0)

    codewords = [int("".join(str(b) for b in bits[k:k + 8]), 2) for k in range(0, len(bits), 8)]
    pads = (0xEC, 0x11)
    pi = 0
    while len(codewords) < total_data:
        codewords.append(pads[pi % 2])
        pi += 1

    data_blocks: list[list[int]] = []
    ecc_blocks: list[list[int]] = []
    pos = 0
    for num, dlen in groups:
        for _ in range(num):
            blk = codewords[pos:pos + dlen]
            pos += dlen
            data_blocks.append(blk)
            ecc_blocks.append(_qr_ecc(blk, ec_len))

    interleaved: list[int] = []
    maxd = max(len(b) for b in data_blocks)
    for k in range(maxd):
        for b in data_blocks:
            if k < len(b):
                interleaved.append(b[k])
    for k in range(ec_len):
        for b in ecc_blocks:
            interleaved.append(b[k])

    return _qr_build_matrix(version, interleaved)


def qr_engine_name() -> str:
    return "библиотека qrcode" if QR_LIB_AVAILABLE else "встроенный генератор (без библиотек)"


def build_qr_matrix(link: str) -> list[list[bool]]:
    if QR_LIB_AVAILABLE:
        qr = qrcode.QRCode(version=None, error_correction=qrcode.constants.ERROR_CORRECT_M,
                           box_size=1, border=0)
        qr.add_data(link)
        qr.make(fit=True)
        return [[bool(c) for c in row] for row in qr.get_matrix()]
    return qr_matrix_builtin(link)


def qr_to_photo(matrix: list[list[bool]], scale: int = 8, border: int = 4,
                dark: str = "#0B0E15", light: str = "#FFFFFF") -> tk.PhotoImage:
    n = len(matrix)
    side = n + border * 2
    img = tk.PhotoImage(width=side, height=side)
    rows: list[list[str]] = []
    for y in range(side):
        row: list[str] = []
        for x in range(side):
            my, mx = y - border, x - border
            inside = 0 <= my < n and 0 <= mx < n
            row.append(dark if (inside and matrix[my][mx]) else light)
        rows.append(row)
    img.put(rows)
    if scale > 1:
        return img.zoom(scale, scale)
    return img


def qr_to_pil(matrix: list[list[bool]], scale: int = 10, border: int = 4):
    if not PIL_AVAILABLE:
        raise RuntimeError("Pillow недоступен")
    n = len(matrix)
    side = n + border * 2
    small = Image.new("RGB", (side, side), (255, 255, 255))
    pixels = []
    for y in range(side):
        for x in range(side):
            my, mx = y - border, x - border
            inside = 0 <= my < n and 0 <= mx < n
            pixels.append((11, 14, 21) if (inside and matrix[my][mx]) else (255, 255, 255))
    small.putdata(pixels)
    resample = getattr(Image, "Resampling", Image).NEAREST
    return small.resize((side * scale, side * scale), resample)


# ===========================================================================
# УСТАНОВКА ЗАВИСИМОСТЕЙ (только по кнопке): Python -> pip -> qrcode/Pillow
# ===========================================================================
_BOOTSTRAP_MUTEX = None
_PY_INSTALLER_URLS = (
    "https://www.python.org/ftp/python/3.12.7/python-3.12.7-amd64.exe",
    "https://www.python.org/ftp/python/3.11.9/python-3.11.9-amd64.exe",
)
_GET_PIP_URL = "https://bootstrap.pypa.io/get-pip.py"


def _child_env() -> dict:
    env = dict(os.environ)
    env[_CHILD_FLAG] = "1"
    env["PIP_DISABLE_PIP_VERSION_CHECK"] = "1"
    env["PYTHONIOENCODING"] = "utf-8"
    env["PYTHONUTF8"] = "1"
    return env


def _hidden_kwargs() -> dict:
    kw: dict = {}
    if os.name == "nt":
        kw["creationflags"] = subprocess.CREATE_NO_WINDOW
        si = subprocess.STARTUPINFO()
        si.dwFlags |= subprocess.STARTF_USESHOWWINDOW
        si.wShowWindow = 0
        kw["startupinfo"] = si
    return kw


def _run_hidden(cmd: list[str], timeout: int = 120) -> tuple[int, str]:
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8",
                           errors="replace", timeout=timeout, env=_child_env(), **_hidden_kwargs())
        return p.returncode, ((p.stdout or "") + (p.stderr or ""))
    except subprocess.TimeoutExpired:
        return -1, f"timeout {timeout}s"
    except Exception as exc:
        return -1, str(exc)


def acquire_bootstrap_lock() -> bool:
    global _BOOTSTRAP_MUTEX
    if os.name != "nt":
        return _BOOTSTRAP_MUTEX is None
    try:
        handle = ctypes.windll.kernel32.CreateMutexW(None, False, "WinWS2_QR_Bootstrap_Mutex")
        if not handle:
            return True
        if ctypes.windll.kernel32.GetLastError() == 183:
            ctypes.windll.kernel32.CloseHandle(handle)
            return False
        _BOOTSTRAP_MUTEX = handle
        return True
    except Exception:
        return True


def release_bootstrap_lock() -> None:
    global _BOOTSTRAP_MUTEX
    if _BOOTSTRAP_MUTEX is not None and os.name == "nt":
        try:
            ctypes.windll.kernel32.ReleaseMutex(_BOOTSTRAP_MUTEX)
            ctypes.windll.kernel32.CloseHandle(_BOOTSTRAP_MUTEX)
        except Exception:
            pass
    _BOOTSTRAP_MUTEX = None


def find_real_python(log: Callable[[str], None]) -> Optional[Path]:
    """Ищет НАСТОЯЩИЙ python.exe. В exe-режиме sys.executable использовать нельзя."""
    me = Path(sys.executable).resolve()
    candidates: list[Path] = []

    if not IS_FROZEN:
        candidates.append(me)

    if os.name == "nt":
        code, out = _run_hidden(["py", "-0p"], timeout=10)
        if code == 0:
            for line in out.splitlines():
                parts = line.strip().split()
                if parts and parts[-1].lower().endswith("python.exe"):
                    candidates.append(Path(parts[-1].strip('"')))
        for probe in ("python", "python3"):
            code, out = _run_hidden(["where", probe], timeout=10)
            if code == 0:
                for line in out.splitlines():
                    line = line.strip().strip('"')
                    if line.lower().endswith("python.exe"):
                        candidates.append(Path(line))
    else:
        for name in ("python3", "python"):
            code, out = _run_hidden(["which", name], timeout=10)
            if code == 0 and out.strip():
                candidates.append(Path(out.strip().splitlines()[0]))

    local_app = os.environ.get("LOCALAPPDATA")
    prog_files = os.environ.get("ProgramFiles")
    prog_files_x86 = os.environ.get("ProgramFiles(x86)")
    for base in filter(None, (local_app, prog_files, prog_files_x86)):
        bp = Path(base)
        for pattern in ("Python*/python.exe", "Programs/Python/Python*/python.exe",
                        "AppData/Local/Programs/Python/Python*/python.exe"):
            try:
                candidates.extend(sorted(bp.glob(pattern), reverse=True))
            except Exception:
                pass
    for root in (Path("C:/"), Path("C:/Program Files")):
        try:
            candidates.extend(sorted(root.glob("Python*/python.exe"), reverse=True))
        except Exception:
            pass

    if os.name == "nt":
        try:
            import winreg
            for hive in (winreg.HKEY_CURRENT_USER, winreg.HKEY_LOCAL_MACHINE):
                for wow in (0, getattr(winreg, "KEY_WOW64_64KEY", 0), getattr(winreg, "KEY_WOW64_32KEY", 0)):
                    try:
                        key = winreg.OpenKey(hive, r"SOFTWARE\Python\PythonCore", 0, winreg.KEY_READ | wow)
                    except OSError:
                        continue
                    idx = 0
                    while True:
                        try:
                            ver = winreg.EnumKey(key, idx)
                        except OSError:
                            break
                        idx += 1
                        try:
                            ip = winreg.OpenKey(key, f"{ver}\\InstallPath")
                            val, _ = winreg.QueryValueEx(ip, "ExecutablePath")
                            if val:
                                candidates.append(Path(val))
                        except Exception:
                            pass
        except Exception:
            pass

    seen: set[Path] = set()
    for cand in candidates:
        try:
            rp = cand.resolve()
        except OSError:
            continue
        if rp in seen:
            continue
        seen.add(rp)
        if IS_FROZEN and rp == me:
            continue
        if "WindowsApps" in str(rp):
            continue
        if not rp.is_file():
            continue
        code, out = _run_hidden([str(rp), "-c", "import sys;print(sys.version.split()[0])"], timeout=15)
        if code == 0 and out.strip() and out.strip()[0].isdigit():
            log(f"[OK] Найден настоящий Python {out.strip()}: {rp}")
            return rp
    log("[WARN] Настоящий Python в системе не найден.")
    return None


def _download(url: str, dest: Path, log: Callable[[str], None]) -> bool:
    try:
        log(f"[GET] {url}")
        last = [-1]

        def hook(block_num: int, block_size: int, total: int) -> None:
            if total <= 0:
                return
            pct = min(100, int(block_num * block_size * 100 / total))
            if pct >= last[0] + 10:
                last[0] = pct
                log(f"[GET] {pct}%")

        urllib.request.urlretrieve(url, str(dest), reporthook=hook)
        log(f"[OK] Скачано: {dest.name} ({dest.stat().st_size // 1024} КБ)")
        return True
    except Exception as exc:
        log(f"[ERROR] Скачивание не удалось: {exc}")
        return False


def download_and_install_python(log: Callable[[str], None]) -> Optional[Path]:
    if os.name != "nt":
        log("[ERROR] Автоустановка Python поддерживается только в Windows.")
        return None
    tmp = Path(os.environ.get("TEMP") or os.environ.get("TMP") or ".")
    installer = tmp / "winws2_python_installer.exe"
    ok = False
    for url in _PY_INSTALLER_URLS:
        if _download(url, installer, log):
            ok = True
            break
    if not ok:
        log("[HINT] Скачайте Python вручную: https://www.python.org/downloads/")
        log("[HINT] При установке отметьте 'Add python.exe to PATH'.")
        return None

    log("[INFO] Запускаю установщик Python (тихо, с pip и добавлением в PATH)...")
    args = [str(installer), "/passive", "InstallAllUsers=0", "PrependPath=1",
            "Include_pip=1", "Include_launcher=1", "Include_test=0", "Shortcuts=0"]
    try:
        p = subprocess.run(args, timeout=900, env=_child_env(), **_hidden_kwargs())
        log(f"[INFO] Установщик завершился с кодом {p.returncode}.")
    except subprocess.TimeoutExpired:
        log("[ERROR] Установщик Python не ответил за 15 минут.")
        return None
    except Exception as exc:
        log(f"[ERROR] Ошибка запуска установщика: {exc}")
        return None

    try:
        import winreg
        for hive, path in ((winreg.HKEY_CURRENT_USER, r"Environment"),
                           (winreg.HKEY_LOCAL_MACHINE,
                            r"SYSTEM\CurrentControlSet\Control\Session Manager\Environment")):
            try:
                key = winreg.OpenKey(hive, path)
                val, _ = winreg.QueryValueEx(key, "Path")
                os.environ["PATH"] = str(val) + ";" + os.environ.get("PATH", "")
            except Exception:
                pass
    except Exception:
        pass

    time.sleep(2.0)
    return find_real_python(log)


def ensure_pip(py: Path, log: Callable[[str], None]) -> bool:
    code, out = _run_hidden([str(py), "-m", "pip", "--version"], timeout=40)
    if code == 0:
        log(f"[OK] pip уже есть: {out.strip().splitlines()[0]}")
        return True
    log("[INFO] pip нет — пробую ensurepip...")
    code, out = _run_hidden([str(py), "-m", "ensurepip", "--upgrade", "--default-pip"], timeout=240)
    if out.strip():
        log(out.strip()[-1500:])
    code, out = _run_hidden([str(py), "-m", "pip", "--version"], timeout=40)
    if code == 0:
        log("[OK] pip установлен через ensurepip.")
        return True
    log("[INFO] ensurepip не помог — качаю get-pip.py...")
    tmp = Path(os.environ.get("TEMP") or ".") / "winws2_get_pip.py"
    if not _download(_GET_PIP_URL, tmp, log):
        return False
    code, out = _run_hidden([str(py), str(tmp)], timeout=420)
    if out.strip():
        log(out.strip()[-1500:])
    try:
        tmp.unlink(missing_ok=True)
    except Exception:
        pass
    code, out = _run_hidden([str(py), "-m", "pip", "--version"], timeout=40)
    if code == 0:
        log("[OK] pip установлен через get-pip.py.")
        return True
    log("[ERROR] Установить pip не удалось.")
    return False


def pip_install_libs(py: Path, log: Callable[[str], None]) -> bool:
    cmd = [str(py), "-m", "pip", "install", "--upgrade", "qrcode", "pillow"]
    log("[CMD] " + " ".join(cmd))
    try:
        proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                text=True, encoding="utf-8", errors="replace", bufsize=1,
                                env=_child_env(), **_hidden_kwargs())
    except Exception as exc:
        log(f"[ERROR] {exc}")
        return False
    try:
        if proc.stdout:
            for line in proc.stdout:
                line = line.rstrip("\r\n")
                if line:
                    log(line)
        proc.wait(timeout=600)
    except subprocess.TimeoutExpired:
        log("[ERROR] pip не ответил за 10 минут.")
        try:
            proc.kill()
        except Exception:
            pass
        return False
    if proc.returncode != 0:
        log(f"[WARN] pip завершился с кодом {proc.returncode}.")
        return False
    code, out = _run_hidden([str(py), "-c", "import qrcode;from PIL import Image;print('OK')"], timeout=40)
    if code == 0 and "OK" in out:
        log("[OK] Библиотеки qrcode и Pillow установлены и импортируются.")
        return True
    log("[WARN] pip отчитался об успехе, но импорт не проходит.")
    return False


# ===========================================================================
# Права администратора (UAC) + ОДИН ЭКЗЕМПЛЯР ПРОГРАММЫ
# ===========================================================================
def is_admin() -> bool:
    if os.name != "nt":
        return os.geteuid() == 0 if hasattr(os, "geteuid") else True
    try:
        return bool(ctypes.windll.shell32.IsUserAnAdmin())
    except Exception:
        return False


def require_admin() -> None:
    """
    Нет прав администратора -> перезапуск через UAC и ОБЯЗАТЕЛЬНЫЙ выход.

    Именно здесь был баг «двух окон»: sys.exit(0) стоял только в ветке
    ошибки (ret <= 32), поэтому при успешном перезапуске старая копия
    продолжала работать и открывала своё окно параллельно с новой.
    """
    if is_admin():
        return
    if os.name != "nt":
        return
    try:
        executable = sys.executable
        if IS_FROZEN:
            args = list(sys.argv[1:])
        else:
            args = [str(Path(sys.argv[0]).resolve()), *sys.argv[1:]]
        params = " ".join(f'"{a}"' if " " in a else a for a in args)
        ret = ctypes.windll.shell32.ShellExecuteW(None, "runas", executable, params, None, 1)
        if ret <= 32:
            try:
                _root = tk.Tk()
                _root.withdraw()
                messagebox.showwarning(
                    "Требуются права администратора",
                    "Для работы winws2 и WinDivert нужны права администратора.\n\n"
                    "Запуск отменён. Повторите запуск и в окне UAC нажмите «Да».",
                )
                _root.destroy()
            except Exception:
                pass
        # КЛЮЧЕВОЕ: выходим в любом случае — и при успехе, и при отказе.
        sys.exit(0)
    except SystemExit:
        raise
    except Exception as exc:
        try:
            _root = tk.Tk()
            _root.withdraw()
            messagebox.showerror(
                "Ошибка повышения прав",
                f"Не удалось запросить права администратора:\n{exc}\n\n"
                "Запустите программу вручную от имени администратора.",
            )
            _root.destroy()
        except Exception:
            pass
        sys.exit(1)


_INSTANCE_MUTEX = None


def acquire_single_instance() -> bool:
    """Второй экземпляр программы не создаём — поднимаем уже открытое окно."""
    global _INSTANCE_MUTEX
    if os.name != "nt":
        return True
    try:
        kernel32 = ctypes.windll.kernel32
        handle = kernel32.CreateMutexW(None, False, _MUTEX_NAME)
        if not handle:
            return True
        if kernel32.GetLastError() == 183:  # ERROR_ALREADY_EXISTS
            kernel32.CloseHandle(handle)
            return False
        _INSTANCE_MUTEX = handle
        return True
    except Exception:
        return True


def release_single_instance() -> None:
    global _INSTANCE_MUTEX
    if _INSTANCE_MUTEX is not None and os.name == "nt":
        try:
            ctypes.windll.kernel32.ReleaseMutex(_INSTANCE_MUTEX)
            ctypes.windll.kernel32.CloseHandle(_INSTANCE_MUTEX)
        except Exception:
            pass
    _INSTANCE_MUTEX = None


def activate_existing_window() -> None:
    if os.name != "nt":
        return
    try:
        user32 = ctypes.windll.user32
        hwnd = user32.FindWindowW(None, APP_TITLE)
        if hwnd:
            user32.ShowWindow(hwnd, 9)  # SW_RESTORE
            user32.SetForegroundWindow(hwnd)
    except Exception:
        pass


# ===========================================================================
# Палитра матового стекла
# ===========================================================================
COLORS: dict[str, str] = {
    "bg": "#0B0E15", "surface": "#1B1F27", "surface_alt": "#272B33",
    "input_bg": "#080A0F", "border": "#3B404A", "border_focus": "#6FA8FF",
    "text": "#F1F5FB", "text_muted": "#A9B2C4", "accent": "#3F7EF6",
    "accent_hover": "#6BA1FF", "accent_pressed": "#2F63D8", "accent_alt": "#A78BFA",
    "secondary": "#21242C", "secondary_hover": "#30343D", "secondary_pressed": "#181B23",
    "danger": "#E25066", "danger_hover": "#FF7D8E", "danger_pressed": "#C43A50",
    "disabled_bg": "#171A22", "disabled_fg": "#5A6270",
    "success": "#34D399", "warning": "#FBBF24",
}
DEFAULT_COLORS: dict[str, str] = dict(COLORS)

COLOR_LABELS: dict[str, str] = {
    "bg": "Фон окна", "surface": "Фон карточек", "surface_alt": "Вторичная поверхность",
    "input_bg": "Фон полей и лога", "border": "Рамка элементов", "border_focus": "Рамка при фокусе",
    "text": "Основной текст", "text_muted": "Приглушённый текст", "accent": "Акцент (главная кнопка)",
    "accent_hover": "Акцент при наведении", "accent_pressed": "Акцент при нажатии",
    "accent_alt": "Дополнительный акцент", "secondary": "Вторичная кнопка",
    "secondary_hover": "Вторичная при наведении", "secondary_pressed": "Вторичная при нажатии",
    "danger": "Опасное действие / Стоп", "success": "Статус «Запущен» / Волна",
    "warning": "Предупреждения в логе",
}

ACTIVE_ANIM_STYLE = "Волна и пульс (Classic Wave)"
ACTIVE_ANIM_ENABLED = True
ACTIVE_ANIM_SPEED = 1.0


def get_anim_profile() -> dict[str, object]:
    if not ACTIVE_ANIM_ENABLED or "Static" in ACTIVE_ANIM_STYLE:
        return {
            "key": "static", "visualizer_mode": "static_flat", "button_effect": "none",
            "button_hover_scale": 1.0, "button_press_scale": 1.0, "button_radius": 10,
            "card_radius": 14, "hover_lift": 0.0, "border_glow": False, "border_pulse": False,
            "scanline_sweep": False, "particle_rain": False, "drawer_anim": "instant",
            "tab_anim": "instant", "status_style": "static_dot", "fps_ms": 120,
            "transition_speed": 1.0, "spring_stiffness": 0.0, "spring_damping": 0.0,
        }
    st = ACTIVE_ANIM_STYLE
    if "Cyber" in st:
        return {
            "key": "cyber", "visualizer_mode": "cyber_radar", "button_effect": "laser_sweep",
            "button_hover_scale": 1.02, "button_press_scale": 0.96, "button_radius": 6,
            "card_radius": 8, "hover_lift": 0.0, "border_glow": True, "border_pulse": True,
            "scanline_sweep": True, "particle_rain": True, "drawer_anim": "slide_glitch",
            "tab_anim": "laser_flash", "status_style": "radar_ping", "fps_ms": 26,
            "transition_speed": 0.28, "spring_stiffness": 0.0, "spring_damping": 0.0,
        }
    if "Spring" in st:
        return {
            "key": "spring", "visualizer_mode": "spring_equalizer", "button_effect": "elastic_ring",
            "button_hover_scale": 1.05, "button_press_scale": 0.87, "button_radius": 16,
            "card_radius": 20, "hover_lift": 2.5, "border_glow": False, "border_pulse": False,
            "scanline_sweep": False, "particle_rain": False, "drawer_anim": "spring_overshoot",
            "tab_anim": "elastic_bounce", "status_style": "bouncy_orb", "fps_ms": 24,
            "transition_speed": 0.24, "spring_stiffness": 0.32, "spring_damping": 0.68,
        }
    if "Neon" in st:
        return {
            "key": "neon", "visualizer_mode": "neon_plasma", "button_effect": "neon_aura",
            "button_hover_scale": 1.03, "button_press_scale": 0.94, "button_radius": 12,
            "card_radius": 16, "hover_lift": 1.2, "border_glow": True, "border_pulse": True,
            "scanline_sweep": False, "particle_rain": True, "drawer_anim": "fade_slide",
            "tab_anim": "neon_glow", "status_style": "double_ring_neon", "fps_ms": 26,
            "transition_speed": 0.25, "spring_stiffness": 0.0, "spring_damping": 0.0,
        }
    if "Soft" in st or "Glide" in st:
        return {
            "key": "soft", "visualizer_mode": "aurora_silk", "button_effect": "silk_glow",
            "button_hover_scale": 1.015, "button_press_scale": 0.98, "button_radius": 14,
            "card_radius": 18, "hover_lift": 1.0, "border_glow": False, "border_pulse": False,
            "scanline_sweep": False, "particle_rain": False, "drawer_anim": "silk_glide",
            "tab_anim": "smooth_crossfade", "status_style": "breathing_halo", "fps_ms": 34,
            "transition_speed": 0.14, "spring_stiffness": 0.0, "spring_damping": 0.0,
        }
    if "Turbo" in st:
        return {
            "key": "turbo", "visualizer_mode": "turbo_spectrum", "button_effect": "shockwave_burst",
            "button_hover_scale": 1.035, "button_press_scale": 0.91, "button_radius": 8,
            "card_radius": 12, "hover_lift": 1.5, "border_glow": True, "border_pulse": False,
            "scanline_sweep": True, "particle_rain": True, "drawer_anim": "snap_slide",
            "tab_anim": "snap_flash", "status_style": "strobe_core", "fps_ms": 20,
            "transition_speed": 0.42, "spring_stiffness": 0.40, "spring_damping": 0.62,
        }
    return {
        "key": "classic", "visualizer_mode": "classic_wave", "button_effect": "water_ripple",
        "button_hover_scale": 1.018, "button_press_scale": 0.965, "button_radius": 11,
        "card_radius": 14, "hover_lift": 0.8, "border_glow": False, "border_pulse": False,
        "scanline_sweep": False, "particle_rain": False, "drawer_anim": "smooth_slide",
        "tab_anim": "smooth_slide", "status_style": "classic_pulse", "fps_ms": 30,
        "transition_speed": 0.22, "spring_stiffness": 0.0, "spring_damping": 0.0,
    }


# ===========================================================================
# Вспомогательные функции
# ===========================================================================
def _lerp_color(hex_a: str, hex_b: str, t: float) -> str:
    t = max(0.0, min(1.0, t))
    try:
        a = hex_a.lstrip("#")
        b = hex_b.lstrip("#")
        if len(a) == 3:
            a = "".join(ch * 2 for ch in a)
        if len(b) == 3:
            b = "".join(ch * 2 for ch in b)
        ra, ga, ba = int(a[0:2], 16), int(a[2:4], 16), int(a[4:6], 16)
        rb, gb, bb = int(b[0:2], 16), int(b[2:4], 16), int(b[4:6], 16)
        r = int(round(ra + (rb - ra) * t))
        g = int(round(ga + (gb - ga) * t))
        bl = int(round(ba + (bb - ba) * t))
        return f"#{r:02X}{g:02X}{bl:02X}"
    except Exception:
        return hex_b


def _ease_out_cubic(t: float) -> float:
    t = max(0.0, min(1.0, t))
    return 1.0 - ((1.0 - t) ** 3)


def _ease_out_back(t: float) -> float:
    t = max(0.0, min(1.0, t))
    c1 = 1.70158
    c3 = c1 + 1.0
    return 1.0 + c3 * ((t - 1.0) ** 3) + c1 * ((t - 1.0) ** 2)


def _ease_in_out_sine(t: float) -> float:
    t = max(0.0, min(1.0, t))
    return -(math.cos(math.pi * t) - 1.0) / 2.0


def _wheel_steps(event: tk.Event) -> int:
    delta = getattr(event, "delta", 0)
    if delta != 0:
        steps = int(round((-delta / 120.0) * 3.0))
        if steps == 0:
            return -3 if delta > 0 else 3
        return steps
    num = getattr(event, "num", None)
    if num == 4:
        return -4
    if num == 5:
        return 4
    return 0


def _bind_wheel_tree(root_widget: tk.Misc, handler: Callable[[tk.Event], str]) -> None:
    stack: list[tk.Misc] = [root_widget]
    while stack:
        w = stack.pop()
        if isinstance(w, tk.Text):
            continue
        try:
            w.bind("<MouseWheel>", handler, add="+")
            w.bind("<Button-4>", handler, add="+")
            w.bind("<Button-5>", handler, add="+")
        except Exception:
            pass
        try:
            stack.extend(w.winfo_children())
        except Exception:
            pass


def enable_windows_dpi_awareness() -> None:
    if os.name != "nt":
        return
    try:
        ctypes.windll.shcore.SetProcessDpiAwareness(2)
    except Exception:
        try:
            ctypes.windll.user32.SetProcessDPIAware()
        except Exception:
            pass


def draw_rounded_rect(canvas: tk.Canvas, x1: float, y1: float, x2: float, y2: float,
                      radius: float, **kwargs) -> int:
    r = max(0.0, min(radius, (x2 - x1) / 2.0, (y2 - y1) / 2.0))
    if r <= 1.5:
        return canvas.create_rectangle(x1, y1, x2, y2, **kwargs)
    points = [
        x1 + r, y1, x2 - r, y1, x2, y1, x2, y1 + r,
        x2, y2 - r, x2, y2, x2 - r, y2, x1 + r, y2,
        x1, y2, x1, y2 - r, x1, y1 + r, x1, y1,
    ]
    return canvas.create_polygon(points, smooth=True, **kwargs)


def _ctk_font(font) -> ctk.CTkFont:
    if isinstance(font, ctk.CTkFont):
        return font
    if isinstance(font, (tuple, list)):
        return ctk.CTkFont(family=font[0], size=int(font[1]),
                           weight=font[2] if len(font) > 2 else "normal")
    return ctk.CTkFont(family="Segoe UI", size=13)


# ===========================================================================
# Виджеты
# ===========================================================================
class RoundedButton(ctk.CTkButton):
    def __init__(self, parent: tk.Misc, text: str, command: Optional[Callable[[], None]] = None,
                 bg_color: str = COLORS["accent"], hover_color: str = COLORS["accent_hover"],
                 pressed_color: str = COLORS["accent_pressed"], fg_color: str = "#FFFFFF",
                 border_color: str = "", radius: int = 12, padx: int = 18, pady: int = 9,
                 font: tuple = ("Segoe UI", 10, "bold"), parent_bg: str = COLORS["bg"]) -> None:
        self._font_tuple = font if isinstance(font, (tuple, list)) else ("Segoe UI", 13)
        self._padx = padx
        self._pady = pady
        self._bg_color = bg_color
        self._hover_color = hover_color
        self._pressed_color = pressed_color
        self._fg_color = fg_color
        self._border_color = border_color
        self._glass_edge = border_color or _lerp_color(bg_color, "#FFFFFF", 0.24)
        self._enabled = True
        f = tkfont.Font(family=self._font_tuple[0], size=int(self._font_tuple[1]),
                        weight=self._font_tuple[2] if len(self._font_tuple) > 2 else "normal")
        super().__init__(
            parent, text=text, command=command,
            width=max(f.measure(text) + padx * 2, 26),
            height=max(f.metrics("linespace") + pady * 2, 26),
            corner_radius=radius, fg_color=bg_color, hover_color=hover_color,
            border_width=1, border_color=self._glass_edge,
            text_color=fg_color, text_color_disabled=COLORS["disabled_fg"],
            font=_ctk_font(font), bg_color="transparent", anchor="center",
        )

    def set_enabled(self, enabled: bool) -> None:
        self._enabled = enabled
        if enabled:
            self.configure(state="normal", fg_color=self._bg_color, hover_color=self._hover_color,
                           text_color=self._fg_color, border_width=1, border_color=self._glass_edge)
        else:
            self.configure(state="disabled", fg_color=COLORS["disabled_bg"],
                           hover_color=COLORS["disabled_bg"], border_width=1,
                           border_color=_lerp_color(COLORS["disabled_bg"], "#FFFFFF", 0.07))

    def set_text(self, text: str) -> None:
        f = tkfont.Font(family=self._font_tuple[0], size=int(self._font_tuple[1]),
                        weight=self._font_tuple[2] if len(self._font_tuple) > 2 else "normal")
        self.configure(text=text, width=max(f.measure(text) + self._padx * 2, 26))

    def set_palette(self, bg_color: str, hover_color: str, pressed_color: str,
                    fg_color: str = "#FFFFFF", border_color: str = "") -> None:
        self._bg_color = bg_color
        self._hover_color = hover_color
        self._pressed_color = pressed_color
        self._fg_color = fg_color
        self._border_color = border_color
        self._glass_edge = border_color or _lerp_color(bg_color, "#FFFFFF", 0.24)
        if self._enabled:
            self.configure(fg_color=bg_color, hover_color=hover_color, text_color=fg_color,
                           border_width=1, border_color=self._glass_edge)


class RoundedCard(ctk.CTkFrame):
    def __init__(self, parent: tk.Misc, bg_color: str = COLORS["surface"],
                 border_color: str = COLORS["border"], parent_bg: str = COLORS["bg"],
                 radius: int = 16, padx: int = 18, pady: int = 16,
                 interactive_hover: bool = False) -> None:
        super().__init__(parent, fg_color=bg_color, corner_radius=radius,
                         border_width=1, border_color=border_color, bg_color="transparent")
        self._border_color = border_color
        self._interactive = interactive_hover
        self.inner = ctk.CTkFrame(self, fg_color="transparent")
        self.inner.pack(fill="both", expand=True, padx=padx, pady=pady)
        if interactive_hover:
            self.bind("<Enter>", lambda _e: self._set_hover(True))
            self.bind("<Leave>", lambda _e: self.after(25, self._hover_check))

    def _set_hover(self, state: bool) -> None:
        if self.winfo_exists():
            self.configure(border_color=COLORS["border_focus"] if state else self._border_color)

    def _hover_check(self) -> None:
        if not self.winfo_exists():
            return
        try:
            x, y = self.winfo_pointerxy()
            w = self.winfo_containing(x, y)
        except Exception:
            w = None
        inside = False
        while w is not None:
            if w is self:
                inside = True
                break
            w = getattr(w, "master", None)
        self._set_hover(inside)


class RoundedEntry(ctk.CTkEntry):
    def __init__(self, parent: tk.Misc, textvariable: tk.StringVar,
                 bg_color: str = COLORS["input_bg"], border_color: str = COLORS["border"],
                 focus_color: str = COLORS["border_focus"], parent_bg: str = COLORS["surface"],
                 radius: int = 10, height: int = 40, font: tuple = ("Segoe UI", 10),
                 width: Optional[int] = None) -> None:
        kwargs = {"width": width} if width is not None else {}
        super().__init__(parent, textvariable=textvariable, fg_color=bg_color,
                         border_color=border_color, border_width=1, corner_radius=radius,
                         height=height, font=_ctk_font(font), text_color=COLORS["text"],
                         bg_color="transparent", **kwargs)
        self._border_color = border_color
        self._focus_color = focus_color
        self.bind("<FocusIn>", lambda _e: self.configure(border_color=self._focus_color))
        self.bind("<FocusOut>", lambda _e: self.configure(border_color=self._border_color))


class ScrollArea:
    def __init__(self, launcher: "WinWS2Launcher", parent: tk.Misc, bg: str) -> None:
        self.launcher = launcher
        self.bg = bg
        self.host = tk.Frame(parent, bg=bg)
        self.canvas = tk.Canvas(self.host, bg=bg, highlightthickness=0, bd=0, relief="flat")
        self.scrollbar = ctk.CTkScrollbar(
            self.host, orientation="vertical", command=self.canvas.yview,
            width=launcher._s(12), fg_color=bg, bg_color=bg,
            button_color=COLORS["surface_alt"], button_hover_color=COLORS["border_focus"],
        )
        self.inner = ctk.CTkFrame(self.canvas, fg_color=bg, corner_radius=0, bg_color=bg)
        self.win_id = self.canvas.create_window(0, 0, window=self.inner, anchor="nw")
        self.inner.bind("<Configure>", lambda _e: self.sync())
        self.canvas.bind("<Configure>", self._on_canvas_configure)
        self.canvas.configure(yscrollcommand=lambda a, b: self.scrollbar.set(float(a), float(b)))
        self.scrollbar.pack(side="right", fill="y", padx=(launcher._s(6), 0))
        self.canvas.pack(side="left", fill="both", expand=True)
        for seq in ("<MouseWheel>", "<Button-4>", "<Button-5>"):
            self.canvas.bind(seq, self.wheel)

    def _on_canvas_configure(self, event: tk.Event) -> None:
        self.canvas.itemconfigure(self.win_id, width=max(120, event.width))
        self.sync()

    def sync(self) -> None:
        if self.canvas.winfo_exists() and self.inner.winfo_exists():
            self.canvas.configure(scrollregion=self.canvas.bbox("all"))

    def wheel(self, event: tk.Event) -> str:
        if self.canvas.winfo_exists() and self.inner.winfo_reqheight() > self.canvas.winfo_height():
            steps = _wheel_steps(event)
            if steps:
                self.canvas.yview_scroll(steps, "units")
        return "break"

    def bind_tree(self) -> None:
        _bind_wheel_tree(self.inner, self.wheel)

    def reset(self) -> None:
        if self.canvas.winfo_exists():
            self.canvas.yview_moveto(0.0)

    def set_offset(self, x: int) -> None:
        if self.canvas.winfo_exists():
            self.canvas.coords(self.win_id, int(x), 0)


# ===========================================================================
# Визуализатор
# ===========================================================================
class NetworkPulseVisualizer(tk.Canvas):
    def __init__(self, parent: tk.Misc, launcher: "WinWS2Launcher", height: int = 200) -> None:
        super().__init__(parent, height=height, bg=COLORS["bg"], highlightthickness=0,
                         bd=0, cursor="hand2")
        self.launcher = launcher
        self._phase = 0.0
        self._scan_pos = 0.62
        self._scan_dir = 1.0
        self._radar_angle = 0.0
        self._packet_count = 0
        self._manual_spikes: list[tuple[float, float, float]] = []
        self._running_blend = 0.0
        self._anim_job: Optional[str] = None
        self._eq_bars = [0.08] * 28
        self._eq_vels = [0.0] * 28
        self._particles = [
            {"x": random.uniform(0.32, 0.96), "y": random.uniform(0.12, 0.88),
             "vx": random.uniform(-0.004, 0.004), "vy": random.uniform(0.004, 0.014),
             "size": random.uniform(1.5, 3.6), "phase": random.uniform(0.0, math.pi * 2.0)}
            for _ in range(26)
        ]
        self.bind("<Configure>", lambda _e: self._render())
        self.bind("<Button-1>", self._on_canvas_click)
        self._schedule_tick()

    def trigger_pulse_spike(self, x_norm: Optional[float] = None, y_norm: Optional[float] = None) -> None:
        px = x_norm if x_norm is not None else random.uniform(0.35, 0.88)
        py = y_norm if y_norm is not None else random.uniform(0.28, 0.72)
        self._manual_spikes.append((px, py, time.monotonic()))
        self._packet_count += 1
        if len(self._manual_spikes) > 10:
            self._manual_spikes = self._manual_spikes[-10:]
        center_idx = int(px * (len(self._eq_bars) - 1))
        for i in range(len(self._eq_bars)):
            dist = abs(i - center_idx)
            if dist <= 5:
                self._eq_vels[i] += (1.0 - dist / 6.0) * 0.28
        self._render()

    def _on_canvas_click(self, event: tk.Event) -> None:
        w = max(1, self.winfo_width())
        h = max(1, self.winfo_height())
        x_norm = max(0.05, min(0.95, event.x / w))
        y_norm = max(0.10, min(0.90, event.y / h))
        self._scan_pos = x_norm
        self.trigger_pulse_spike(x_norm, y_norm)

    def _schedule_tick(self) -> None:
        if self._anim_job is not None:
            try:
                self.after_cancel(self._anim_job)
            except Exception:
                pass
            self._anim_job = None
        if self.winfo_exists():
            prof = get_anim_profile()
            spd = max(0.4, self.launcher._anim_speed_multiplier())
            delay = max(16, int(round(int(prof["fps_ms"]) / spd))) if prof["key"] != "static" else 140
            self._anim_job = self.after(delay, self._tick)

    def _tick(self) -> None:
        self._anim_job = None
        if not self.winfo_exists():
            return
        prof = get_anim_profile()
        running = self.launcher._is_winws2_running()
        can_anim = (self.launcher._can_animate() and prof["key"] != "static"
                    and not (running and self.launcher._is_pulse_suppressed()))
        spd = self.launcher._anim_speed_multiplier()
        target_blend = 1.0 if running else 0.0
        if prof["key"] == "static":
            self._running_blend = target_blend
        elif abs(self._running_blend - target_blend) > 0.005:
            self._running_blend += (target_blend - self._running_blend) * min(0.6, 0.18 * spd)
        else:
            self._running_blend = target_blend
        if can_anim:
            mode_mult = 1.65 if prof["key"] == "turbo" else (0.65 if prof["key"] == "soft" else 1.0)
            self._phase = (self._phase + 0.025 * spd * mode_mult) % (math.pi * 400.0)
            self._radar_angle = (self._radar_angle + 0.055 * spd * mode_mult) % (math.pi * 2.0)
            if running:
                self._scan_pos += 0.0036 * spd * mode_mult * self._scan_dir
                if self._scan_pos >= 0.92:
                    self._scan_pos, self._scan_dir = 0.92, -1.0
                elif self._scan_pos <= 0.34:
                    self._scan_pos, self._scan_dir = 0.34, 1.0
                if random.random() < 0.055 * spd * mode_mult:
                    self._packet_count += 1
            n_bars = len(self._eq_bars)
            for i in range(n_bars):
                xn = i / max(1, n_bars - 1)
                if running:
                    wave_target = (0.28 + 0.34 * abs(math.sin(self._phase * 1.4 + xn * 5.2))
                                   + 0.24 * abs(math.cos(self._phase * 2.1 - xn * 8.5)))
                    if random.random() < 0.04 * spd:
                        self._eq_vels[i] += random.uniform(0.06, 0.16)
                else:
                    wave_target = 0.08 + 0.05 * math.sin(self._phase * 0.8 + xn * 4.0)
                force = (wave_target - self._eq_bars[i]) * 0.24
                self._eq_vels[i] = (self._eq_vels[i] + force) * 0.76
                self._eq_bars[i] = max(0.04, min(1.05, self._eq_bars[i] + self._eq_vels[i]))
            for pt in self._particles:
                pt["phase"] += 0.06 * spd
                if prof["key"] == "cyber":
                    pt["y"] += pt["vy"] * spd * (1.5 if running else 0.5)
                    if pt["y"] > 0.92:
                        pt["y"] = 0.10
                        pt["x"] = random.uniform(0.34, 0.96)
                else:
                    pt["x"] += pt["vx"] * spd * (1.8 if running else 0.5)
                    pt["y"] += math.sin(pt["phase"]) * 0.0035 * spd
                    if pt["x"] > 0.96:
                        pt["x"] = 0.34
                    elif pt["x"] < 0.34:
                        pt["x"] = 0.96
        now = time.monotonic()
        self._manual_spikes = [(px, py, ts) for (px, py, ts) in self._manual_spikes if (now - ts) < 1.4]
        self._render()
        self._schedule_tick()

    def _wave_envelope(self, x_norm: float, running: bool, now: float) -> float:
        blend = self._running_blend
        idle_h = 0.06 * math.sin(x_norm * math.pi * 3.0 + self._phase * 0.7)
        if blend <= 0.01 and not self._manual_spikes:
            return idle_h
        p1 = (0.14 + (self._phase * 0.085)) % 1.18 - 0.09
        p2 = (0.58 + (self._phase * 0.062)) % 1.24 - 0.12
        p3 = (0.86 + (self._phase * 0.110)) % 1.30 - 0.15
        g1 = 0.56 * math.exp(-((x_norm - p1) ** 2) / 0.0038)
        g2 = 0.96 * math.exp(-((x_norm - p2) ** 2) / 0.0046)
        g3 = 0.42 * math.exp(-((x_norm - p3) ** 2) / 0.0029)
        carrier = 0.85 + 0.15 * math.cos((x_norm - p2) * 34.0 - self._phase * 2.5)
        active_h = (g1 + g2 + g3) * carrier * blend
        manual_h = 0.0
        for sx, _sy, born in self._manual_spikes:
            age = now - born
            decay = max(0.0, 1.0 - age / 1.4)
            ripple = math.sin(age * 16.0) * 0.25 + 0.85
            manual_h += 1.05 * decay * ripple * math.exp(-((x_norm - sx) ** 2) / 0.0032)
        return idle_h * (1.0 - blend * 0.6) + active_h + manual_h

    def _render_classic_wave(self, w, h, card_bg, primary, glow, running, now) -> None:
        s = self.launcher._s
        grid_col = _lerp_color(card_bg, COLORS["border"], 0.35)
        for gx_ratio in (0.36, 0.52, 0.68, 0.84):
            gx = w * gx_ratio
            self.create_line(gx, s(16), gx, h - s(16), fill=grid_col, width=1, dash=(2, 6))
        baseline_y, mirror_y, max_amp = h * 0.66, h * 0.82, h * 0.37
        steps = max(90, min(200, w // 6))
        xs: list[float] = []
        amps: list[float] = []
        for i in range(steps + 1):
            xn = i / steps
            xs.append(s(6) + xn * (w - s(12)))
            amps.append(self._wave_envelope(xn, running, now) * max_amp)
        dash_coords: list[float] = []
        for i in range(len(xs)):
            dash_coords.extend([xs[i], mirror_y - amps[i] * 0.22])
        if len(dash_coords) >= 4:
            self.create_line(*dash_coords, fill=_lerp_color(card_bg, COLORS["accent_alt"], 0.42),
                             width=1, dash=(4, 6), smooth=True)
        layers = 8
        for layer_idx in range(1, layers + 1):
            ratio = layer_idx / layers
            is_top = layer_idx == layers
            layer_col = glow if is_top else _lerp_color(card_bg, primary, 0.14 + 0.62 * (ratio ** 1.35))
            pts: list[float] = []
            for i in range(len(xs)):
                pts.extend([xs[i], baseline_y - amps[i] * ratio])
            if len(pts) >= 4:
                self.create_line(*pts, fill=layer_col, width=max(2, s(2)) if is_top else 1, smooth=True)
        scan_x = s(6) + self._scan_pos * (w - s(12))
        cap_w = max(s(6), 6)
        draw_rounded_rect(
            self, scan_x - cap_w * 0.5, h * 0.14, scan_x + cap_w * 0.5, h * 0.88,
            radius=cap_w * 0.5, fill=_lerp_color(card_bg, "#FFFFFF", 0.08),
            outline=_lerp_color(COLORS["border"], primary, 0.48 if running else 0.22), width=1.2,
        )
        dot_y = baseline_y - self._wave_envelope(self._scan_pos, running, now) * max_amp
        self.create_oval(scan_x - s(6), dot_y - s(6), scan_x + s(6), dot_y + s(6),
                         fill=_lerp_color(card_bg, primary, 0.35), outline="")
        self.create_oval(scan_x - s(3), dot_y - s(3), scan_x + s(3), dot_y + s(3), fill=glow, outline="")

    def _render_cyber_radar(self, w, h, card_bg, primary, glow, running, now) -> None:
        s = self.launcher._s
        grid_c = _lerp_color(card_bg, primary, 0.16)
        for gx in range(int(w * 0.34), w - s(12), s(32)):
            self.create_line(gx, s(12), gx, h - s(12), fill=grid_c, width=1)
        for gy in range(s(24), h - s(12), s(28)):
            self.create_line(w * 0.34, gy, w - s(12), gy, fill=grid_c, width=1)
        for pt in self._particles:
            px, py = pt["x"] * w, pt["y"] * h
            tail = s(14) if running else s(6)
            self.create_line(px, py - tail, px, py, fill=_lerp_color(card_bg, primary, 0.45), width=1.4)
            self.create_oval(px - 1.5, py - 1.5, px + 1.5, py + 1.5, fill=glow, outline="")
        rcx, rcy = w * 0.78, h * 0.52
        max_r = min(w * 0.18, h * 0.40)
        for ring_mul in (0.35, 0.68, 1.0):
            rr = max_r * ring_mul
            self.create_oval(rcx - rr, rcy - rr, rcx + rr, rcy + rr,
                             outline=_lerp_color(card_bg, primary, 0.38 if running else 0.22),
                             width=1.1, dash=(3, 4) if ring_mul < 1.0 else ())
        self.create_line(rcx - max_r, rcy, rcx + max_r, rcy, fill=grid_c, width=1)
        self.create_line(rcx, rcy - max_r, rcx, rcy + max_r, fill=grid_c, width=1)
        for trail in range(6):
            ang = self._radar_angle - trail * 0.14
            col_t = _lerp_color(card_bg, primary if trail > 0 else glow, 0.15 + 0.65 * ((6 - trail) / 6.0))
            self.create_line(rcx, rcy, rcx + math.cos(ang) * max_r, rcy + math.sin(ang) * max_r,
                             fill=col_t, width=2.2 if trail == 0 else 1.2)
        if running:
            for idx_b in range(4):
                b_ang = idx_b * 1.65 + 0.4
                b_dist = max_r * (0.3 + 0.55 * ((idx_b * 37) % 10) / 10.0)
                bx, by = rcx + math.cos(b_ang) * b_dist, rcy + math.sin(b_ang) * b_dist
                diff_ang = abs((self._radar_angle - b_ang + math.pi) % (2 * math.pi) - math.pi)
                ping = max(0.15, 1.0 - diff_ang / 1.2)
                br = s(2) + ping * s(3)
                self.create_oval(bx - br, by - br, bx + br, by + br,
                                 fill=_lerp_color(card_bg, glow, ping), outline="")
        scan_x = w * 0.34 + ((self._scan_pos - 0.34) / 0.58) * (w * 0.62)
        self.create_line(scan_x, s(8), scan_x, h - s(8), fill=glow, width=1.8)
        self.create_line(scan_x - s(4), s(8), scan_x - s(4), h - s(8),
                         fill=_lerp_color(card_bg, primary, 0.32), width=1)
        b_len = s(14)
        self.create_line(s(4), s(4) + b_len, s(4), s(4), s(4) + b_len, s(4), fill=glow, width=2)
        self.create_line(w - s(4) - b_len, h - s(4), w - s(4), h - s(4), w - s(4), h - s(4) - b_len,
                         fill=glow, width=2)

    def _render_spring_equalizer(self, w, h, card_bg, primary, glow, running, now) -> None:
        s = self.launcher._s
        n_bars = len(self._eq_bars)
        area_x1, area_x2 = w * 0.36, w - s(22)
        slot_w = max(80.0, area_x2 - area_x1) / n_bars
        bar_w = max(s(4), slot_w * 0.62)
        base_y, max_bar_h = h * 0.84, h * 0.60
        self.create_line(area_x1, base_y + s(3), area_x2, base_y + s(3),
                         fill=_lerp_color(card_bg, primary, 0.35), width=1.5)
        for i, val in enumerate(self._eq_bars):
            bx = area_x1 + i * slot_w + (slot_w - bar_w) * 0.5
            bh = max(s(6), val * max_bar_h)
            by1 = base_y - bh
            intensity = min(1.0, val)
            bar_col = (_lerp_color(primary, glow, intensity * 0.75) if running
                       else _lerp_color(card_bg, primary, 0.42 + 0.35 * intensity))
            draw_rounded_rect(self, bx, by1, bx + bar_w, base_y, radius=bar_w * 0.48,
                              fill=bar_col, outline="")
            cap_y = by1 - s(5) - abs(self._eq_vels[i]) * s(18)
            cap_r = max(2.0, bar_w * 0.36)
            self.create_oval(bx + bar_w * 0.5 - cap_r, cap_y - cap_r,
                             bx + bar_w * 0.5 + cap_r, cap_y + cap_r,
                             fill=glow if running else primary, outline="")

    def _render_neon_plasma(self, w, h, card_bg, primary, glow, running, now) -> None:
        s = self.launcher._s
        sec_neon = COLORS["accent_alt"] if running else COLORS["border_focus"]
        cy = h * 0.54
        amp = h * (0.28 if running else 0.11) * max(0.35, self._running_blend + 0.25)
        for pt in self._particles:
            px, py = pt["x"] * w, pt["y"] * h
            r = s(2) + math.sin(pt["phase"]) * s(1.4)
            self.create_oval(px - r, py - r, px + r, py + r,
                             fill=glow if int(pt["phase"] * 10) % 2 == 0 else sec_neon, outline="")
        steps = 110
        pts_a: list[float] = []
        pts_b: list[float] = []
        for i in range(steps + 1):
            xn = i / steps
            x_px = w * 0.34 + xn * (w * 0.63)
            env = math.sin(xn * math.pi)
            y_a = cy + math.sin(xn * 9.0 - self._phase * 1.8) * amp * env
            y_b = cy + math.sin(xn * 9.0 - self._phase * 1.8 + math.pi) * amp * env
            pts_a.extend([x_px, y_a])
            pts_b.extend([x_px, y_b])
            if i % 8 == 0 and running:
                self.create_line(x_px, y_a, x_px, y_b, fill=_lerp_color(card_bg, sec_neon, 0.35), width=1.1)
        if len(pts_a) >= 4:
            self.create_line(*pts_a, fill=_lerp_color(card_bg, primary, 0.35), width=s(6), smooth=True)
            self.create_line(*pts_a, fill=glow, width=s(2), smooth=True)
        if len(pts_b) >= 4:
            self.create_line(*pts_b, fill=_lerp_color(card_bg, sec_neon, 0.35), width=s(6), smooth=True)
            self.create_line(*pts_b, fill=sec_neon, width=s(2), smooth=True)

    def _render_aurora_silk(self, w, h, card_bg, primary, glow, running, now) -> None:
        s = self.launcher._s
        c_mid = _lerp_color(primary, COLORS["accent_alt"], 0.5)
        ribbons = [
            (0.62, 0.22, 1.0, 0.0, primary, s(3)),
            (0.56, 0.18, 1.35, 1.4, c_mid, s(2)),
            (0.68, 0.15, 0.85, 2.7, glow, s(2)),
            (0.50, 0.12, 1.6, 4.0, _lerp_color(card_bg, primary, 0.55), s(1)),
        ]
        amp_scale = 1.0 if running else 0.42
        for base_r, amp_r, freq, offset, col, lw in ribbons:
            pts: list[float] = []
            for i in range(101):
                xn = i / 100
                x_px = s(8) + xn * (w - s(16))
                y_px = h * base_r - (
                    math.sin(xn * math.pi * 2.2 * freq + self._phase * 0.9 + offset) * 0.65
                    + math.cos(xn * math.pi * 1.4 - self._phase * 0.6 + offset) * 0.35
                ) * (h * amp_r * amp_scale)
                pts.extend([x_px, y_px])
            if len(pts) >= 4:
                self.create_line(*pts, fill=col, width=max(1, int(lw)), smooth=True)

    def _render_turbo_spectrum(self, w, h, card_bg, primary, glow, running, now) -> None:
        s = self.launcher._s
        cy = h * 0.55
        max_amp = h * (0.34 if running else 0.12)
        upper: list[float] = []
        lower: list[float] = []
        for i in range(85):
            xn = i / 84
            x_px = w * 0.34 + xn * (w * 0.63)
            env = self._wave_envelope(xn, running, now)
            jitter = math.sin(xn * 28.0 + self._phase * 3.2) * 0.25 if running else 0.05
            amp_px = (abs(env) + abs(jitter) * 0.3) * max_amp
            upper.extend([x_px, cy - amp_px])
            lower.extend([x_px, cy + amp_px * 0.75])
            if i % 3 == 0:
                self.create_line(x_px, cy - amp_px, x_px, cy + amp_px * 0.75,
                                 fill=_lerp_color(card_bg, primary, 0.38 if running else 0.2), width=1.4)
        if len(upper) >= 4:
            self.create_line(*upper, fill=glow, width=s(2), smooth=True)
            self.create_line(*lower, fill=primary, width=s(2), smooth=True)
        for sx, sy, born in self._manual_spikes:
            prog = min(1.0, (now - born) / 1.1)
            rad = s(12) + prog * s(95)
            self.create_oval(sx * w - rad, sy * h - rad, sx * w + rad, sy * h + rad,
                             outline=_lerp_color(glow, card_bg, prog), width=2.0)

    def _render_static_flat(self, w, h, card_bg, primary, running) -> None:
        s = self.launcher._s
        bar_x1, bar_x2, bar_y = w * 0.38, w - s(24), h * 0.56
        draw_rounded_rect(self, bar_x1, bar_y - s(6), bar_x2, bar_y + s(6), radius=s(6),
                          fill=COLORS["surface_alt"], outline=COLORS["border"], width=1)
        if running:
            draw_rounded_rect(self, bar_x1, bar_y - s(6), bar_x2, bar_y + s(6), radius=s(6),
                              fill=primary, outline="")

    def _render(self) -> None:
        if not self.winfo_exists():
            return
        self.delete("all")
        s, f = self.launcher._s, self.launcher._f
        w = max(320, self.winfo_width())
        h = max(140, self.winfo_height())
        prof = get_anim_profile()
        vis_mode = str(prof["visualizer_mode"])
        running = self.launcher._is_winws2_running()
        now = time.monotonic()
        card_bg = _lerp_color(COLORS["bg"], COLORS["surface"], 0.85)
        primary = COLORS["success"] if running else COLORS["accent"]
        glow = _lerp_color(primary, "#FFFFFF", 0.30)
        if prof["border_pulse"] and running:
            pulse = _ease_in_out_sine(abs(((self._phase * 0.35) % 1.0) * 2.0 - 1.0))
            border_col = _lerp_color(primary, "#FFFFFF", 0.15 + 0.35 * pulse)
            border_w = 1.8
        else:
            border_col = _lerp_color(COLORS["border"], primary, 0.42 if running else 0.15)
            border_w = 1.2
        plate_rad = s(int(prof["card_radius"]))
        draw_rounded_rect(self, 1, 1, w - 1, h - 1, radius=plate_rad, fill=card_bg,
                          outline=border_col, width=border_w)
        sheen_h = max(8, int(h * 0.38))
        for yy in range(3, sheen_h):
            t = (yy - 3) / max(1, sheen_h - 3)
            alpha = 0.085 * ((1.0 - t) ** 1.7)
            if alpha <= 0.004:
                break
            self.create_line(plate_rad, yy, w - plate_rad, yy,
                             fill=_lerp_color(card_bg, "#FFFFFF", alpha), width=1)
        self.create_line(plate_rad, 2, w - plate_rad, 2,
                         fill=_lerp_color(border_col, "#FFFFFF", 0.35), width=1)
        if vis_mode == "cyber_radar":
            self._render_cyber_radar(w, h, card_bg, primary, glow, running, now)
        elif vis_mode == "spring_equalizer":
            self._render_spring_equalizer(w, h, card_bg, primary, glow, running, now)
        elif vis_mode == "neon_plasma":
            self._render_neon_plasma(w, h, card_bg, primary, glow, running, now)
        elif vis_mode == "aurora_silk":
            self._render_aurora_silk(w, h, card_bg, primary, glow, running, now)
        elif vis_mode == "turbo_spectrum":
            self._render_turbo_spectrum(w, h, card_bg, primary, glow, running, now)
        elif vis_mode == "static_flat":
            self._render_static_flat(w, h, card_bg, primary, running)
        else:
            self._render_classic_wave(w, h, card_bg, primary, glow, running, now)
        pad_l = s(22)
        if running:
            up_str = self.launcher._format_uptime(getattr(self.launcher, "_winws2_start_ts", None))
            hero_title = "Обход работает"
            hero_sub = f"Активен · сессия {up_str} · импульсов: {self._packet_count}"
            badge_txt, badge_fg = "● АКТИВЕН", COLORS["success"]
        else:
            hero_title = "Обход остановлен"
            hero_sub = "Нажмите «Запустить», чтобы активировать фильтрацию трафика"
            badge_txt, badge_fg = "○ ОЖИДАНИЕ", COLORS["text_muted"]
        draw_rounded_rect(
            self, pad_l, s(16), pad_l + s(118), s(38),
            radius=s(6 if vis_mode == "cyber_radar" else 11),
            fill=_lerp_color(card_bg, badge_fg, 0.18),
            outline=_lerp_color(card_bg, badge_fg, 0.45), width=1,
        )
        self.create_text(pad_l + s(59), s(27), text=badge_txt, fill=badge_fg,
                         font=("Segoe UI", f(8), "bold"))
        self.create_text(pad_l, s(66), text=hero_title, anchor="w", fill=COLORS["text"],
                         font=("Segoe UI", f(20), "bold"))
        self.create_text(pad_l, s(95), text=hero_sub, anchor="w", fill=COLORS["text_muted"],
                         font=("Segoe UI", f(9)))
        anim_short = self.launcher.animation_preset_var.get().split("(")[0].strip()
        self.create_text(pad_l, h - s(20),
                         text=f"Режим анимации: {anim_short}  ·  Клик по панели = пинг-импульс",
                         anchor="w", fill=_lerp_color(COLORS["text_muted"], primary, 0.35),
                         font=("Segoe UI", f(8)))
        self.create_text(
            w - s(20), s(27),
            text=f"Пресет: {self.launcher._active_preset_display_name()}   •   Списков: {len(self.launcher._parse_list_paths())}",
            anchor="e", fill=COLORS["text_muted"], font=("Segoe UI", f(9), "bold"),
        )


# ===========================================================================
# Главное окно
# ===========================================================================
class WinWS2Launcher(ctk.CTk):
    def __init__(self) -> None:
        enable_windows_dpi_awareness()
        super().__init__()
        ctk.set_widget_scaling(1.0)
        ctk.set_window_scaling(1.0)
        self._scale = self._detect_scale()
        self.tk.call("tk", "scaling", 96.0 * self._scale / 72.0)
        self.base_dir = Path(sys.executable if IS_FROZEN else __file__).resolve().parent
        self.title(APP_TITLE)
        self._apply_app_icon(self)
        self.geometry(f"{int(1000 * self._scale)}x{int(760 * self._scale)}")
        self.minsize(int(900 * self._scale), int(650 * self._scale))
        self.configure(fg_color=COLORS["bg"])

        self.process: Optional[subprocess.Popen] = None
        self._reader_thread: Optional[threading.Thread] = None
        self._stop_event = threading.Event()
        self._winws2_start_ts: Optional[float] = None
        self._tg_proxy_start_ts: Optional[float] = None

        self.preset_dir_var = tk.StringVar(value=str(self.base_dir))
        self.selected_presets_var = tk.StringVar(value="")
        self.selected_lists_var = tk.StringVar(value="")
        self.preset_var = tk.StringVar(value=str(self._find_default_preset()))
        self.exe_var = tk.StringVar(value=str(self._find_default_exe()))
        self.lua_dir_var = tk.StringVar(value=str(self._find_default_lua_root()))
        default_list = self._find_default_list()
        self.list_var = tk.StringVar(value=str(default_list) if default_list else "")
        self.args_var = tk.StringVar(value="")
        self.status_var = tk.StringVar(value="Остановлен")
        self.custom_colors: dict[str, str] = dict(COLORS)
        self.animations_enabled_var = tk.BooleanVar(value=True)
        self.animation_preset_var = tk.StringVar(value="Волна и пульс (Classic Wave)")

        self.tg_proxy_enabled_var = tk.BooleanVar(value=False)
        self.tg_proxy_autostart_var = tk.BooleanVar(value=True)
        self.tg_proxy_mode_var = tk.StringVar(value="tgws-proxy")
        self.tg_proxy_host_var = tk.StringVar(value="127.0.0.1")
        self.tg_proxy_port_var = tk.StringVar(value="1080")
        self.tg_proxy_secret_var = tk.StringVar(value="")
        self.tg_proxy_exe_var = tk.StringVar(value=str(self._find_default_tg_proxy()))
        self.tg_proxy_args_var = tk.StringVar(value="")

        self.qr_auto_install_var = tk.BooleanVar(value=False)

        self.log_highlight_keywords_var = tk.BooleanVar(value=True)
        self.log_hide_noise_var = tk.BooleanVar(value=False)
        self.log_noise_patterns_var = tk.StringVar(value="debug, trace, keepalive, ping")
        self.log_timestamps_var = tk.BooleanVar(value=True)
        self.log_autosave_enabled_var = tk.BooleanVar(value=False)
        self.log_autosave_path_var = tk.StringVar(value=str(self.base_dir / "logs"))
        self.animation_speed_var = tk.StringVar(value="Нормальная")
        self.disable_pulse_when_running_var = tk.BooleanVar(value=False)
        self.close_action_var = tk.StringVar(value="stop_all")
        self.log_level_filter_var = tk.StringVar(value="all")
        self.log_count_var = tk.StringVar(value="0 строк")
        self._log_entries: list[str] = []
        self.tg_proxy_process: Optional[subprocess.Popen] = None

        self._drawer_open = False
        self._drawer_active_tab = "paths_launch"
        self._drawer_anim_job: Optional[str] = None
        self._drawer_area: Optional[ScrollArea] = None
        self._nav_search_entry: Optional[ctk.CTkEntry] = None
        self._shell: Optional[ctk.CTkFrame] = None
        self._dashboard: Optional[ctk.CTkFrame] = None
        self._drawer: Optional[ctk.CTkFrame] = None
        self._pulse_job: Optional[str] = None
        self._pulse_phase = 0.0
        self._dep_win: Optional[ctk.CTkToplevel] = None
        self._dep_busy = False

        self._load_saved_settings()
        self._sync_global_anim_state()
        self._apply_palette(self.custom_colors, rebuild=False)
        self._build_ui()
        if self.args_var.get() and hasattr(self, "args_text"):
            self.args_text.delete("1.0", "end")
            self.args_text.insert("1.0", self.args_var.get())
        self._bind_autosave()
        self._refresh_status_ui(running=False)
        self.after(120, self._autostart_tg_proxy_if_enabled)
        self.protocol("WM_DELETE_WINDOW", self._on_close)
        self.bind("<Escape>", self._on_escape, add="+")
        self.bind("<Control-k>", self._on_ctrl_k, add="+")
        self.bind("<Control-K>", self._on_ctrl_k, add="+")
        self._bind_hotkeys()

        self.after(200, lambda: self._append_log(
            f"[INFO] Режим запуска: {'EXE-сборка' if IS_FROZEN else 'Python-скрипт'}; "
            f"права администратора: {'ДА' if is_admin() else 'НЕТ'}."))
        self.after(260, lambda: self._append_log(f"[QR] Генератор QR: {qr_engine_name()}."))
        self.after(600, self._maybe_autoinstall_qr)

    # ------------------------- Масштаб и шрифты -------------------------
    def _detect_scale(self) -> float:
        if os.name == "nt":
            try:
                hdc = ctypes.windll.user32.GetDC(0)
                dpi = ctypes.windll.gdi32.GetDeviceCaps(hdc, 88)
                ctypes.windll.user32.ReleaseDC(0, hdc)
                if dpi > 0:
                    return max(1.0, min(2.5, dpi / 96.0))
            except Exception:
                pass
        try:
            if self.winfo_screenwidth() >= 2560:
                return 1.25
        except Exception:
            pass
        return 1.0

    def _s(self, px: int) -> int:
        return max(1, int(round(px * self._scale)))

    def _f(self, size: int) -> int:
        return max(8, int(round(size * self._scale)))

    def _font(self, size: int, weight: str = "normal") -> ctk.CTkFont:
        return ctk.CTkFont(family="Segoe UI", size=self._f(size), weight=weight)

    # ------------------------- Состояние процессов -------------------------
    def _is_winws2_running(self) -> bool:
        return bool((self.process is not None and self.process.poll() is None)
                    or self.status_var.get() in ("Запущен", "winws2: ВКЛ"))

    def _is_tg_proxy_running(self) -> bool:
        proc = getattr(self, "tg_proxy_process", None)
        if proc is not None and proc.poll() is None:
            return True
        if proc is not None and proc.poll() is not None:
            self.tg_proxy_process = None
        return False

    def _active_preset_display_name(self) -> str:
        raw = self.selected_presets_var.get().strip() or self.preset_var.get().strip()
        if not raw:
            return "не выбран"
        first = raw.replace(";", ",").split(",")[0].strip().strip('"')
        p = Path(first)
        if not p.exists() and not self.selected_presets_var.get().strip():
            return "по умолчанию"
        return p.stem or p.name

    def _format_uptime(self, start_ts: Optional[float]) -> str:
        if not start_ts:
            return "00:00:00"
        elapsed = max(0, int(time.monotonic() - start_ts))
        hours, rem = divmod(elapsed, 3600)
        mins, secs = divmod(rem, 60)
        return f"{hours:02d}:{mins:02d}:{secs:02d}"

    # ------------------------- Иконка и настройки -------------------------
    def _apply_app_icon(self, target_win: Optional[tk.Misc] = None) -> None:
        win_obj = target_win or self
        base_dir = getattr(self, "base_dir",
                           Path(sys.executable if IS_FROZEN else __file__).resolve().parent)
        for ico_path in (Path(r"C:\BypassTool\icon\zapret.ico"),
                         base_dir / "icon" / "zapret.ico", base_dir / "zapret.ico"):
            if ico_path.is_file():
                try:
                    if os.name == "nt":
                        win_obj.iconbitmap(default=str(ico_path))
                    else:
                        photo = tk.PhotoImage(file=str(ico_path))
                        win_obj.iconphoto(True, photo)
                        self._icon_photo_ref = photo
                    return
                except Exception:
                    pass

    def _fallback_settings_file_path(self) -> Path:
        appdata = os.environ.get("APPDATA")
        if appdata:
            return Path(appdata) / "WinWS2ControlPanel" / "winws2_settings.json"
        return Path.home() / ".winws2_settings.json"

    def _settings_file_path(self) -> Path:
        primary = self.base_dir / "winws2_settings.json"
        if primary.is_file():
            return primary
        fallback = self._fallback_settings_file_path()
        return fallback if fallback.is_file() else primary

    def _candidate_settings_paths(self) -> list[Path]:
        return [self.base_dir / "winws2_settings.json", self._fallback_settings_file_path()]

    def _find_default_tg_proxy(self) -> str:
        exe_parent = (Path(self.exe_var.get().strip().strip('"')).parent
                      if hasattr(self, "exe_var") and self.exe_var.get().strip() else self.base_dir)
        candidates = [
            self.base_dir / "TgWsProxy_windows.exe",
            exe_parent / "TgWsProxy_windows.exe",
            self.base_dir.parent / "TgWsProxy_windows.exe",
            self.base_dir / "tgws-proxy" / "TgWsProxy_windows.exe",
            exe_parent / "tgws-proxy" / "TgWsProxy_windows.exe",
        ]
        seen: set[Path] = set()
        for c in candidates:
            try:
                rp = c.resolve()
            except OSError:
                continue
            if rp in seen:
                continue
            seen.add(rp)
            if rp.is_file():
                return str(rp)
        return str((exe_parent / "TgWsProxy_windows.exe").resolve())

    def _load_saved_settings(self) -> None:
        cfg_path: Optional[Path] = None
        for p in self._candidate_settings_paths():
            if p.is_file():
                cfg_path = p
                break
        if cfg_path is None:
            return
        try:
            data = json.loads(cfg_path.read_text(encoding="utf-8"))
        except Exception:
            return
        if not isinstance(data, dict):
            return
        if isinstance(data.get("preset_dir"), str) and data["preset_dir"].strip():
            self.preset_dir_var.set(data["preset_dir"].strip())
        if isinstance(data.get("selected_presets"), str):
            self.selected_presets_var.set(data["selected_presets"].strip())
        if isinstance(data.get("selected_lists"), str):
            self.selected_lists_var.set(data["selected_lists"].strip())
        if isinstance(data.get("preset"), str) and data["preset"].strip():
            self.preset_var.set(data["preset"].strip())
        if isinstance(data.get("exe"), str) and data["exe"].strip():
            self.exe_var.set(data["exe"].strip())
        if isinstance(data.get("lua_dir"), str) and data["lua_dir"].strip():
            self.lua_dir_var.set(data["lua_dir"].strip())
        if isinstance(data.get("list"), str):
            self.list_var.set(data["list"].strip())
        if isinstance(data.get("args"), str):
            self.args_var.set(data["args"])
        if isinstance(data.get("animations_enabled"), bool):
            self.animations_enabled_var.set(data["animations_enabled"])
        if isinstance(data.get("animation_preset"), str) and data["animation_preset"].strip():
            self.animation_preset_var.set(data["animation_preset"].strip())
        saved_colors = data.get("custom_colors")
        if isinstance(saved_colors, dict):
            for k, v in saved_colors.items():
                if k in COLORS and isinstance(v, str):
                    val = v.strip()
                    if val.startswith("#") and len(val) in (4, 7):
                        self.custom_colors[k] = val.upper()
        qr_cfg = data.get("qr")
        if isinstance(qr_cfg, dict) and isinstance(qr_cfg.get("auto_install"), bool):
            self.qr_auto_install_var.set(qr_cfg["auto_install"])
        tg_cfg = data.get("tg_proxy")
        if isinstance(tg_cfg, dict):
            if isinstance(tg_cfg.get("enabled"), bool):
                self.tg_proxy_enabled_var.set(tg_cfg["enabled"])
            if isinstance(tg_cfg.get("autostart"), bool):
                self.tg_proxy_autostart_var.set(tg_cfg["autostart"])
            if isinstance(tg_cfg.get("mode"), str) and tg_cfg["mode"].strip():
                self.tg_proxy_mode_var.set(tg_cfg["mode"].strip())
            if isinstance(tg_cfg.get("host"), str) and tg_cfg["host"].strip():
                self.tg_proxy_host_var.set(tg_cfg["host"].strip())
            if isinstance(tg_cfg.get("port"), str) and tg_cfg["port"].strip():
                self.tg_proxy_port_var.set(tg_cfg["port"].strip())
            if isinstance(tg_cfg.get("secret"), str):
                self.tg_proxy_secret_var.set(tg_cfg["secret"].strip())
            if isinstance(tg_cfg.get("exe"), str) and tg_cfg["exe"].strip():
                p_tg = Path(tg_cfg["exe"].strip().strip('"'))
                if p_tg.name.lower() == "tgws-proxy.exe":
                    p_tg = p_tg.with_name("TgWsProxy_windows.exe")
                if not p_tg.is_file():
                    resolved_default = Path(self._find_default_tg_proxy())
                    if resolved_default.is_file():
                        p_tg = resolved_default
                self.tg_proxy_exe_var.set(str(p_tg))
            if isinstance(tg_cfg.get("args"), str):
                self.tg_proxy_args_var.set(tg_cfg["args"])
        log_cfg = data.get("log_filter")
        if isinstance(log_cfg, dict):
            if isinstance(log_cfg.get("highlight_keywords"), bool):
                self.log_highlight_keywords_var.set(log_cfg["highlight_keywords"])
            if isinstance(log_cfg.get("hide_noise"), bool):
                self.log_hide_noise_var.set(log_cfg["hide_noise"])
            if isinstance(log_cfg.get("noise_patterns"), str):
                self.log_noise_patterns_var.set(log_cfg["noise_patterns"])
            if isinstance(log_cfg.get("timestamps"), bool):
                self.log_timestamps_var.set(log_cfg["timestamps"])
        log_as_cfg = data.get("log_autosave")
        if isinstance(log_as_cfg, dict):
            if isinstance(log_as_cfg.get("enabled"), bool):
                self.log_autosave_enabled_var.set(log_as_cfg["enabled"])
            if isinstance(log_as_cfg.get("path"), str) and log_as_cfg["path"].strip():
                raw_p = log_as_cfg["path"].strip()
                p_obj = Path(raw_p)
                if p_obj.suffix.lower() in (".txt", ".log"):
                    raw_p = str(p_obj.parent)
                self.log_autosave_path_var.set(raw_p)
        anim_cfg = data.get("animation_tuning")
        if isinstance(anim_cfg, dict):
            if isinstance(anim_cfg.get("speed"), str) and anim_cfg["speed"].strip() in ("Плавная", "Нормальная", "Быстрая"):
                self.animation_speed_var.set(anim_cfg["speed"].strip())
            if isinstance(anim_cfg.get("disable_pulse_when_running"), bool):
                self.disable_pulse_when_running_var.set(anim_cfg["disable_pulse_when_running"])
        win_cfg = data.get("window_behavior")
        if isinstance(win_cfg, dict):
            if isinstance(win_cfg.get("close_action"), str) and win_cfg["close_action"].strip() in ("stop_all", "keep_background"):
                self.close_action_var.set(win_cfg["close_action"].strip())

    def _save_settings(self, *_args) -> None:
        raw_args = (self.args_text.get("1.0", "end-1c")
                    if (hasattr(self, "args_text") and self.args_text.winfo_exists())
                    else self.args_var.get())
        payload = {
            "preset_dir": self.preset_dir_var.get().strip(),
            "selected_presets": self.selected_presets_var.get().strip(),
            "selected_lists": self.selected_lists_var.get().strip(),
            "preset": self.preset_var.get().strip(),
            "exe": self.exe_var.get().strip(),
            "lua_dir": self.lua_dir_var.get().strip(),
            "list": self.list_var.get().strip(),
            "args": raw_args,
            "animations_enabled": bool(self.animations_enabled_var.get()),
            "animation_preset": self.animation_preset_var.get(),
            "custom_colors": dict(self.custom_colors),
            "qr": {"auto_install": bool(self.qr_auto_install_var.get())},
            "tg_proxy": {
                "enabled": bool(self.tg_proxy_enabled_var.get()),
                "autostart": bool(self.tg_proxy_autostart_var.get()),
                "mode": self.tg_proxy_mode_var.get().strip(),
                "host": self.tg_proxy_host_var.get().strip(),
                "port": self.tg_proxy_port_var.get().strip(),
                "secret": self.tg_proxy_secret_var.get().strip(),
                "exe": self.tg_proxy_exe_var.get().strip(),
                "args": self.tg_proxy_args_var.get(),
            },
            "log_filter": {
                "highlight_keywords": bool(self.log_highlight_keywords_var.get()),
                "hide_noise": bool(self.log_hide_noise_var.get()),
                "noise_patterns": self.log_noise_patterns_var.get().strip(),
                "timestamps": bool(self.log_timestamps_var.get()),
            },
            "log_autosave": {
                "enabled": bool(self.log_autosave_enabled_var.get()),
                "path": self.log_autosave_path_var.get().strip(),
            },
            "animation_tuning": {
                "speed": self.animation_speed_var.get(),
                "disable_pulse_when_running": bool(self.disable_pulse_when_running_var.get()),
            },
            "window_behavior": {"close_action": self.close_action_var.get()},
        }
        serialized = json.dumps(payload, ensure_ascii=False, indent=2)
        for target in self._candidate_settings_paths():
            try:
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(serialized, encoding="utf-8")
                return
            except OSError:
                continue
        if hasattr(self, "log_text"):
            self._append_log("[WARN] Не удалось сохранить winws2_settings.json ни в одну из директорий.")

    def _bind_autosave(self) -> None:
        for var in (self.preset_dir_var, self.selected_presets_var, self.selected_lists_var,
                    self.preset_var, self.exe_var, self.lua_dir_var, self.list_var, self.args_var,
                    self.animations_enabled_var, self.animation_preset_var, self.qr_auto_install_var,
                    self.tg_proxy_enabled_var, self.tg_proxy_autostart_var, self.tg_proxy_mode_var,
                    self.tg_proxy_host_var, self.tg_proxy_port_var, self.tg_proxy_secret_var,
                    self.tg_proxy_exe_var, self.tg_proxy_args_var, self.log_highlight_keywords_var,
                    self.log_hide_noise_var, self.log_noise_patterns_var, self.log_timestamps_var,
                    self.animation_speed_var, self.disable_pulse_when_running_var, self.close_action_var,
                    self.log_autosave_enabled_var, self.log_autosave_path_var):
            var.trace_add("write", self._save_settings)
        if hasattr(self, "args_text") and self.args_text.winfo_exists():
            self.args_text.bind("<KeyRelease>", self._save_settings, add="+")
            self.args_text.bind("<<Paste>>", lambda _e: self.after_idle(self._save_settings), add="+")
            self.args_text.bind("<FocusOut>", self._save_settings, add="+")

    def _apply_palette(self, palette: dict[str, str], rebuild: bool = True) -> None:
        for k, v in palette.items():
            if k in COLORS:
                COLORS[k] = v
                self.custom_colors[k] = v
        if not rebuild:
            return
        was_drawer_open = bool(self._drawer_open)
        saved_entries = list(self._log_entries)
        log_snapshot = (self.log_text.get("1.0", "end-1c")
                        if (hasattr(self, "log_text") and self.log_text.winfo_exists()) else "")
        args_snapshot = (self.args_text.get("1.0", "end-1c")
                         if (hasattr(self, "args_text") and self.args_text.winfo_exists())
                         else self.args_var.get())
        running = self._is_winws2_running()
        self._build_ui()
        if args_snapshot:
            self.args_var.set(args_snapshot)
            if hasattr(self, "args_text") and self.args_text.winfo_exists():
                self.args_text.delete("1.0", "end")
                self.args_text.insert("1.0", args_snapshot)
        if saved_entries:
            self._log_entries = saved_entries
            self._rebuild_filtered_log()
        elif log_snapshot:
            self._log_entries = [ln for ln in log_snapshot.splitlines() if ln]
            self._rebuild_filtered_log()
        self._refresh_status_ui(running=running)
        if was_drawer_open:
            self._open_inline_drawer(animate=False)
        self._save_settings()

    def _sync_global_anim_state(self) -> None:
        global ACTIVE_ANIM_STYLE, ACTIVE_ANIM_ENABLED, ACTIVE_ANIM_SPEED
        ACTIVE_ANIM_ENABLED = bool(self.animations_enabled_var.get())
        ACTIVE_ANIM_STYLE = self.animation_preset_var.get() if ACTIVE_ANIM_ENABLED else "Static"
        ACTIVE_ANIM_SPEED = self._anim_speed_multiplier()

    # ------------------------- Анимационные помощники -------------------------
    def _can_animate(self) -> bool:
        return bool(getattr(self, "animations_enabled_var", None) and self.animations_enabled_var.get())

    def _anim_speed_multiplier(self) -> float:
        spd = self.animation_speed_var.get() if hasattr(self, "animation_speed_var") else "Нормальная"
        if spd == "Плавная":
            return 0.65
        if spd == "Быстрая":
            return 1.55
        return 1.0

    def _is_pulse_suppressed(self) -> bool:
        if not getattr(self, "disable_pulse_when_running_var", None) or not self.disable_pulse_when_running_var.get():
            return False
        return self._is_winws2_running()

    def _anim_step_scale(self) -> float:
        if not self._can_animate():
            return 0.0
        preset = self.animation_preset_var.get()
        base = 1.0
        if "Турбо" in preset or "Turbo" in preset:
            base = 1.45
        elif "Неон" in preset or "Neon" in preset or "Cyber" in preset:
            base = 1.2
        elif "Мягк" in preset or "Soft" in preset or "Glide" in preset:
            base = 0.72
        return base * self._anim_speed_multiplier()

    def _anim_delay(self, base_ms: int = 14) -> int:
        scale = self._anim_step_scale()
        return 10 if scale <= 0 else max(10, int(round(base_ms / scale)))

    def _fade_in_window(self, win: tk.Misc, target_alpha: float = 1.0, step: float = 0.2) -> None:
        try:
            win.attributes("-alpha", target_alpha)
        except Exception:
            return
        if not self._can_animate() or get_anim_profile()["key"] == "static":
            return
        try:
            win.attributes("-alpha", 0.0)
        except Exception:
            return
        cur = [0.0]

        def _tick() -> None:
            if not win.winfo_exists():
                return
            cur[0] = min(1.0, cur[0] + step)
            try:
                win.attributes("-alpha", _ease_out_cubic(cur[0]) * target_alpha)
            except Exception:
                return
            if cur[0] < 1.0:
                win.after(14, _tick)
            else:
                try:
                    win.attributes("-alpha", target_alpha)
                except Exception:
                    pass

        win.after(12, _tick)

    def _reset_colors(self) -> None:
        self.custom_colors = dict(DEFAULT_COLORS)
        self._save_settings()
        self._apply_palette(self.custom_colors, rebuild=True)
        self._append_log("[INFO] Цвета сброшены к встроенной палитре.")

    def _select_animation_preset(self, preset_name: str, enabled: Optional[bool] = None) -> None:
        if enabled is not None:
            self.animations_enabled_var.set(bool(enabled))
        self.animation_preset_var.set(preset_name)
        if "Static" in preset_name:
            self.animations_enabled_var.set(False)
        elif enabled is None:
            self.animations_enabled_var.set(True)
        self._sync_global_anim_state()
        self._save_settings()
        self._apply_palette(self.custom_colors, rebuild=True)
        self._start_zapret_transition_anim(starting=self._is_winws2_running())
        self._append_log(f"[INFO] Применён стиль анимации и вида: {self.animation_preset_var.get()}")

    # ------------------------- Утилиты и сеть -------------------------
    def _flush_dns_cache(self, parent: Optional[tk.Misc] = None) -> None:
        if os.name != "nt":
            messagebox.showinfo("DNS-кэш", "Очистка DNS-кэша доступна только в Windows.", parent=parent or self)
            return
        try:
            res = subprocess.run(["ipconfig", "/flushdns"], capture_output=True, text=True,
                                 encoding="oem", errors="replace", timeout=8, **_hidden_kwargs())
            out = (res.stdout or res.stderr or "").strip()
            self._append_log(f"[DNS] Очистка DNS-кэша выполнена (код {res.returncode}).")
            if out:
                self._append_log(f"[DNS] {out.splitlines()[-1]}")
            messagebox.showinfo("DNS-кэш", "DNS-кэш Windows очищен.", parent=parent or self)
        except Exception as exc:
            messagebox.showerror("DNS-кэш", f"Не удалось очистить DNS-кэш:\n{exc}", parent=parent or self)

    def _copy_launch_command(self, parent: Optional[tk.Misc] = None) -> None:
        try:
            cmd = self._build_command()
            cmd_str = subprocess.list2cmdline(cmd) if os.name == "nt" else " ".join(shlex.quote(x) for x in cmd)
        except Exception as exc:
            raw_args = (self.args_text.get("1.0", "end-1c")
                        if (hasattr(self, "args_text") and self.args_text.winfo_exists())
                        else self.args_var.get())
            cmd_str = f'"{self.exe_var.get().strip()}" {raw_args}'.strip()
            self._append_log(f"[WARN] Команда скопирована частично ({exc}).")
        try:
            self.clipboard_clear()
            self.clipboard_append(cmd_str)
            self.update()
            self._append_log("[INFO] Команда запуска скопирована в буфер обмена.")
            messagebox.showinfo("Буфер обмена", "Команда запуска скопирована в буфер обмена.", parent=parent or self)
        except Exception as exc:
            messagebox.showerror("Буфер обмена", f"Не удалось скопировать команду:\n{exc}", parent=parent or self)

    def _check_endpoints_reachability(self, parent: Optional[tk.Misc] = None) -> None:
        import socket
        targets = [("Discord Gateway", "gateway.discord.gg", 443),
                   ("YouTube", "www.youtube.com", 443),
                   ("Telegram", "telegram.org", 443),
                   ("Cloudflare DNS", "1.1.1.1", 443)]

        def _worker() -> None:
            lines: list[str] = []
            for label, host, port in targets:
                try:
                    with socket.create_connection((host, port), timeout=2.5):
                        lines.append(f"• {label} ({host}:{port}) — доступен")
                except Exception as e:
                    lines.append(f"• {label} ({host}:{port}) — недоступен ({type(e).__name__})")

            def _done() -> None:
                for line in lines:
                    self._append_log(f"[NET] {line}")
                if hasattr(self, "pulse_viz") and self.pulse_viz.winfo_exists():
                    self.pulse_viz.trigger_pulse_spike(0.72)
                if parent is None or parent.winfo_exists():
                    messagebox.showinfo("Проверка соединений", "\n".join(lines), parent=parent or self)

            if self.winfo_exists():
                self.after(0, _done)

        self._append_log("[NET] Проверка доступности основных узлов...")
        threading.Thread(target=_worker, daemon=True).start()

    def _audit_domain_lists(self, parent: Optional[tk.Misc] = None) -> None:
        paths = self._parse_list_paths()
        if not paths:
            messagebox.showinfo("Аудит списков", "Списки доменов (.txt) пока не указаны.", parent=parent or self)
            return
        total_files = total_domains = total_dups = 0
        seen: set[str] = set()
        details: list[str] = []
        for p in paths:
            if not p.is_file():
                details.append(f"• {p.name}: файл не найден")
                continue
            total_files += 1
            count_here = dups_here = 0
            try:
                for raw in p.read_text(encoding="utf-8", errors="replace").splitlines():
                    dom = raw.strip().lower()
                    if not dom or dom.startswith("#") or dom.startswith(";"):
                        continue
                    count_here += 1
                    total_domains += 1
                    if dom in seen:
                        dups_here += 1
                        total_dups += 1
                    else:
                        seen.add(dom)
                details.append(f"• {p.name}: {count_here} записей (дублей: {dups_here})")
            except OSError as exc:
                details.append(f"• {p.name}: ошибка чтения ({exc})")
        summary = (f"Проверено файлов: {total_files}\n"
                   f"Всего записей: {total_domains} (уникальных: {len(seen)}, дублей: {total_dups})\n\n"
                   + "\n".join(details[:10]))
        self._append_log(f"[LISTS] Аудит списков: файлов={total_files}, записей={total_domains}, дублей={total_dups}")
        messagebox.showinfo("Аудит списков доменов", summary, parent=parent or self)

    def _backup_settings_file(self, parent: Optional[tk.Misc] = None) -> None:
        self._save_settings()
        src_cfg = self._settings_file_path()
        if not src_cfg.is_file():
            messagebox.showwarning("Резервная копия", "Файл winws2_settings.json ещё не создан.", parent=parent or self)
            return
        bak_path = src_cfg.with_suffix(".bak.json")
        try:
            bak_path.write_text(src_cfg.read_text(encoding="utf-8"), encoding="utf-8")
            self._append_log(f"[INFO] Создана резервная копия настроек: {bak_path}")
            messagebox.showinfo("Резервная копия", f"Сохранено в:\n{bak_path}", parent=parent or self)
        except OSError as exc:
            messagebox.showerror("Резервная копия", f"Не удалось создать копию:\n{exc}", parent=parent or self)

    def _restart_winws2_process(self, parent: Optional[tk.Misc] = None) -> None:
        self._append_log("[INFO] Перезапуск процесса winws2...")
        self.stop_process()
        self.after(250, self.start_process)

    def _export_log_to_file(self, parent: Optional[tk.Misc] = None) -> None:
        content = (self.log_text.get("1.0", "end-1c")
                   if (hasattr(self, "log_text") and self.log_text.winfo_exists()) else "")
        if not content.strip():
            messagebox.showinfo("Экспорт лога", "Журнал вывода пока пуст.", parent=parent or self)
            return
        target = filedialog.asksaveasfilename(
            parent=parent or self, title="Сохранить лог как...", initialdir=str(self.base_dir),
            initialfile="winws2_log.txt", defaultextension=".txt",
            filetypes=[("Text files (*.txt)", "*.txt"), ("Log files (*.log)", "*.log"), ("All files", "*.*")],
        )
        if not target:
            return
        try:
            Path(target).write_text(content, encoding="utf-8")
            self._append_log(f"[INFO] Лог сохранён в файл: {target}")
            messagebox.showinfo("Экспорт лога", f"Лог сохранён:\n{target}", parent=parent or self)
        except OSError as exc:
            messagebox.showerror("Экспорт лога", f"Не удалось сохранить лог:\n{exc}", parent=parent or self)

    def _clean_empty_lines_in_lists(self, parent: Optional[tk.Misc] = None) -> None:
        paths = self._parse_list_paths()
        if not paths:
            messagebox.showinfo("Очистка списков", "Списки доменов (.txt) не выбраны.", parent=parent or self)
            return
        updated_files = removed_lines = 0
        for p in paths:
            if not p.is_file():
                continue
            try:
                orig = p.read_text(encoding="utf-8", errors="replace").splitlines()
                cleaned = [ln.strip() for ln in orig if ln.strip()]
                diff = len(orig) - len(cleaned)
                if diff > 0:
                    p.write_text("\n".join(cleaned) + ("\n" if cleaned else ""), encoding="utf-8")
                    updated_files += 1
                    removed_lines += diff
            except OSError as exc:
                self._append_log(f"[WARN] Ошибка очистки {p.name}: {exc}")
        self._append_log(f"[LISTS] Удалено пустых строк: {removed_lines} в {updated_files} файл(ах).")
        messagebox.showinfo("Очистка пустых строк",
                            f"Обработано файлов: {updated_files}\nУдалено пустых строк: {removed_lines}",
                            parent=parent or self)

    def _deduplicate_domain_lists(self, parent: Optional[tk.Misc] = None) -> None:
        paths = self._parse_list_paths()
        if not paths:
            messagebox.showinfo("Удаление дублей", "Списки доменов (.txt) не выбраны.", parent=parent or self)
            return
        seen: set[str] = set()
        updated_files = removed_dups = 0
        for p in paths:
            if not p.is_file():
                continue
            try:
                lines = p.read_text(encoding="utf-8", errors="replace").splitlines()
                new_lines: list[str] = []
                file_removed = 0
                for idx, raw in enumerate(lines):
                    s = raw.strip()
                    if not s:
                        continue
                    is_comment = s.startswith(("#", ";"))
                    key = f"__comment__:{idx}:{s}" if is_comment else s.lower()
                    if not is_comment and key in seen:
                        file_removed += 1
                        removed_dups += 1
                        continue
                    if not is_comment:
                        seen.add(key)
                    new_lines.append(s)
                if file_removed > 0:
                    p.write_text("\n".join(new_lines) + ("\n" if new_lines else ""), encoding="utf-8")
                    updated_files += 1
            except OSError as exc:
                self._append_log(f"[WARN] Ошибка дедупликации {p.name}: {exc}")
        self._append_log(f"[LISTS] Удалено дубликатов доменов: {removed_dups} в {updated_files} файл(ах).")
        messagebox.showinfo("Удаление дублей",
                            f"Обновлено файлов: {updated_files}\nУдалено дубликатов: {removed_dups}",
                            parent=parent or self)

    def _check_lua_and_exe_integrity(self, parent: Optional[tk.Misc] = None) -> None:
        exe_p = Path(self.exe_var.get().strip().strip('"'))
        lua_root = self._resolve_lua_cwd()
        lua_dir = lua_root / "lua" if (lua_root / "lua").is_dir() else lua_root
        lua_files = sorted(lua_dir.glob("*.lua")) if lua_dir.is_dir() else []
        exe_ok = exe_p.is_file()
        exe_size_mb = round(exe_p.stat().st_size / (1024 * 1024), 2) if exe_ok else 0.0
        report = (f"Исполняемый файл (.exe): {'OK' if exe_ok else 'НЕ НАЙДЕН'}\n"
                  f"Путь: {exe_p} ({exe_size_mb} МБ)\n"
                  f"Рабочая папка Lua: {lua_root}\n"
                  f"Найдено .lua скриптов: {len(lua_files)}")
        self._append_log(f"[CHECK] EXE={exe_ok} ({exe_size_mb} MB), Lua скриптов={len(lua_files)} в {lua_dir}")
        messagebox.showinfo("Проверка целостности", report, parent=parent or self)

    def _show_network_adapters_info(self, parent: Optional[tk.Misc] = None) -> None:
        import socket
        hostname = socket.gethostname()
        try:
            local_ip = socket.gethostbyname(hostname)
        except OSError:
            local_ip = "не определён"
        info_lines = [f"Имя ПК: {hostname}", f"Локальный IP: {local_ip}"]
        if os.name == "nt":
            try:
                res = subprocess.run(["netsh", "interface", "ipv4", "show", "interfaces"],
                                     capture_output=True, text=True, encoding="oem", errors="replace",
                                     timeout=6, **_hidden_kwargs())
                active = [ln.strip() for ln in (res.stdout or "").splitlines()
                          if "connected" in ln.lower() or "подключен" in ln.lower()]
                if active:
                    info_lines.append("Активные интерфейсы:")
                    info_lines.extend(f"  • {x}" for x in active[:6])
            except Exception:
                pass
        self._append_log(f"[NET] Хост={hostname}, IP={local_ip}")
        messagebox.showinfo("Сетевые интерфейсы", "\n".join(info_lines), parent=parent or self)

    def _toggle_topmost_window(self, parent: Optional[tk.Misc] = None) -> None:
        new_state = not bool(self.attributes("-topmost"))
        self.attributes("-topmost", new_state)
        state_ru = "ВКЛЮЧЁН" if new_state else "ВЫКЛЮЧЁН"
        self._append_log(f"[UI] Режим «Поверх всех окон»: {state_ru}")
        messagebox.showinfo("Поверх всех окон", f"Режим закрепления поверх окон: {state_ru}", parent=parent or self)

    def _reset_window_geometry(self, parent: Optional[tk.Misc] = None) -> None:
        win_w, win_h = int(1000 * self._scale), int(760 * self._scale)
        self.geometry(f"{win_w}x{win_h}")
        self._append_log(f"[UI] Размер главного окна сброшен к {win_w}x{win_h}.")
        messagebox.showinfo("Размер окна", f"Размер окна восстановлен: {win_w}x{win_h}", parent=parent or self)

    def _open_settings_json_folder(self, parent: Optional[tk.Misc] = None) -> None:
        self._save_settings()
        cfg_p = self._settings_file_path()
        target_dir = cfg_p.parent if cfg_p.parent.exists() else self.base_dir
        try:
            if os.name == "nt":
                os.startfile(str(target_dir))
            else:
                subprocess.Popen(["xdg-open", str(target_dir)])
            self._append_log(f"[INFO] Открыта папка настроек: {target_dir}")
        except OSError as exc:
            messagebox.showerror("Папка настроек", f"Не удалось открыть папку:\n{exc}", parent=parent or self)

    def _show_launcher_diagnostics_summary(self, parent: Optional[tk.Misc] = None) -> None:
        summary = (
            f"Режим запуска: {'EXE-сборка' if IS_FROZEN else 'Python-скрипт'}\n"
            f"Статус winws2: {'Запущен' if self._is_winws2_running() else 'Остановлен'}\n"
            f"Статус TG прокси: {'Запущен' if self._is_tg_proxy_running() else 'Остановлен'}\n"
            f"Активный пресет: {self._active_preset_display_name()}\n"
            f"Режим анимации: {self.animation_preset_var.get()}\n"
            f"Выбрано списков (.txt): {len(self._parse_list_paths())}\n"
            f"Файл настроек: {self._settings_file_path()}\n"
            f"Права администратора: {'ДА' if is_admin() else 'НЕТ'}\n"
            f"QR-генератор: {qr_engine_name()}\n"
            f"qrcode установлен: {'да' if QR_LIB_AVAILABLE else 'нет (не требуется)'}\n"
            f"Pillow доступен: {'да' if PIL_AVAILABLE else 'нет'}"
        )
        self._append_log("[INFO] Сформирована сводка состояния лаунчера.")
        messagebox.showinfo("Сводка диагностики", summary, parent=parent or self)

    # ------------------------- TG WS прокси -------------------------
    def _validate_tg_ws_proxy_path(self, raw_path: str) -> Path:
        cleaned = raw_path.strip().strip('"')
        if not cleaned:
            raise ValueError("Укажите путь к исполняемому файлу TG WS прокси.")
        p = Path(cleaned)
        if not p.is_file():
            raise FileNotFoundError(f"Файл не найден:\n{p}")
        if not any(m in p.name.lower() for m in ("tgwsproxy", "tgws-proxy", "tg_ws_proxy", "tgws")):
            raise ValueError(f"Выбранный файл не похож на TG WS прокси:\n{p.name}\n\n"
                             "Ожидается исполняемый файл TgWsProxy (например, TgWsProxy_windows.exe).")
        return p.resolve()

    def _choose_custom_tg_ws_proxy(self, parent: Optional[tk.Misc] = None) -> None:
        chosen = filedialog.askopenfilename(
            parent=parent or self, title="Укажите путь к своему TG WS прокси",
            initialdir=str(self.base_dir),
            filetypes=[("Executable files (*.exe)", "*.exe"), ("All files", "*.*")],
        )
        if not chosen:
            return
        try:
            valid_path = self._validate_tg_ws_proxy_path(chosen)
        except Exception as exc:
            messagebox.showerror("Ошибка TG WS прокси", str(exc), parent=parent or self)
            self._append_log(f"[ERROR] Отклонён путь к TG WS прокси: {chosen}")
            return
        self.tg_proxy_exe_var.set(str(valid_path))
        self._save_settings()
        self._append_log(f"[INFO] Подключён TG WS прокси: {valid_path}")

    def _build_tg_proxy_command(self) -> list[str]:
        exe_path = self._validate_tg_ws_proxy_path(self.tg_proxy_exe_var.get())
        cmd = [str(exe_path)]
        mode = self.tg_proxy_mode_var.get().strip()
        host = self.tg_proxy_host_var.get().strip() or "127.0.0.1"
        port = self.tg_proxy_port_var.get().strip() or "1080"
        secret = self.tg_proxy_secret_var.get().strip()
        if mode:
            cmd.extend(["--mode", mode])
        cmd.extend(["--host", host, "--port", port])
        if secret:
            cmd.extend(["--secret", secret])
        extra = self.tg_proxy_args_var.get().strip()
        if extra:
            cmd.extend(shlex.split(extra, posix=False))
        return cmd

    def _autostart_tg_proxy_if_enabled(self) -> None:
        if self.tg_proxy_enabled_var.get() and self.tg_proxy_autostart_var.get():
            self.start_tg_proxy(silent_on_missing=True)

    def _read_tg_proxy_output(self, proc: subprocess.Popen) -> None:
        try:
            if not proc.stdout:
                return
            for line in proc.stdout:
                cleaned = line.rstrip("\r\n")
                if cleaned:
                    self._append_log(f"[TG] {cleaned}")
        except Exception:
            pass

    def _find_telegram_executable(self) -> Optional[Path]:
        candidates: list[Path] = []
        local_app = os.environ.get("LOCALAPPDATA")
        app_data = os.environ.get("APPDATA")
        prog_files = os.environ.get("ProgramFiles")
        prog_files_x86 = os.environ.get("ProgramFiles(x86)")
        if local_app:
            candidates.extend([Path(local_app) / "Telegram Desktop" / "Telegram.exe",
                               Path(local_app) / "Programs" / "Telegram Desktop" / "Telegram.exe"])
        if app_data:
            candidates.append(Path(app_data) / "Telegram Desktop" / "Telegram.exe")
        if prog_files:
            candidates.append(Path(prog_files) / "Telegram Desktop" / "Telegram.exe")
        if prog_files_x86:
            candidates.append(Path(prog_files_x86) / "Telegram Desktop" / "Telegram.exe")
        candidates.extend([self.base_dir / "Telegram.exe",
                           self.base_dir / "Telegram Desktop" / "Telegram.exe"])
        seen: set[Path] = set()
        for c in candidates:
            try:
                rp = c.resolve()
            except OSError:
                continue
            if rp in seen:
                continue
            seen.add(rp)
            if rp.is_file():
                return rp
        return None

    def launch_telegram(self, parent: Optional[tk.Misc] = None) -> None:
        tg_exe = self._find_telegram_executable()
        if tg_exe is not None:
            try:
                subprocess.Popen([str(tg_exe)], cwd=str(tg_exe.parent))
                self._append_log(f"[TG] Запущен Telegram: {tg_exe}")
                return
            except OSError as exc:
                self._append_log(f"[WARN] Не удалось запустить Telegram.exe напрямую: {exc}")
        try:
            if os.name == "nt":
                os.startfile("tg://")
            else:
                subprocess.Popen(["xdg-open", "tg://"])
            self._append_log("[TG] Вызван запуск Telegram (tg://)")
        except OSError as exc:
            messagebox.showerror("Запуск Telegram", f"Не удалось запустить Telegram:\n{exc}", parent=parent or self)

    def start_tg_proxy(self, silent_on_missing: bool = False) -> None:
        if self.tg_proxy_process and self.tg_proxy_process.poll() is None:
            self._append_log("[INFO] TgWsProxy_windows.exe уже запущен.")
            return
        try:
            cmd = self._build_tg_proxy_command()
        except (FileNotFoundError, ValueError) as exc:
            if not silent_on_missing:
                messagebox.showerror("TG прокси", str(exc))
            else:
                self._append_log(f"[WARN] Автозапуск TgWsProxy_windows.exe пропущен: {exc}")
            return
        try:
            proc = subprocess.Popen(cmd, cwd=str(Path(cmd[0]).resolve().parent),
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                    text=True, encoding="utf-8", errors="replace", **_hidden_kwargs())
            self.tg_proxy_process = proc
            self._tg_proxy_start_ts = time.monotonic()
            self._draw_tg_status_pill()
            threading.Thread(target=self._read_tg_proxy_output, args=(proc,), daemon=True).start()
            self._append_log(f"[INFO] Запущен TgWsProxy_windows.exe ({self.tg_proxy_mode_var.get()}): {' '.join(cmd)}")
        except OSError as exc:
            if not silent_on_missing:
                messagebox.showerror("TG прокси", f"Не удалось запустить TG прокси:\n{exc}")
            else:
                self._append_log(f"[WARN] Ошибка запуска TgWsProxy_windows.exe: {exc}")

    def stop_tg_proxy(self) -> None:
        proc = self.tg_proxy_process
        self.tg_proxy_process = None
        self._tg_proxy_start_ts = None
        if not proc or proc.poll() is not None:
            return
        try:
            proc.terminate()
            proc.wait(timeout=3)
        except subprocess.TimeoutExpired:
            proc.kill()
        except OSError:
            pass
        self._append_log("[INFO] TgWsProxy_windows.exe остановлен.")

    def _build_tg_proxy_link(self) -> str:
        mode = self.tg_proxy_mode_var.get().strip()
        host = self.tg_proxy_host_var.get().strip() or "127.0.0.1"
        port = self.tg_proxy_port_var.get().strip() or "1080"
        secret = self.tg_proxy_secret_var.get().strip()
        if mode == "mtproto" and secret:
            return f"https://t.me/proxy?server={host}&port={port}&secret={secret}"
        return f"https://t.me/socks?server={host}&port={port}"

    def _generate_tg_secret(self, mode: str = "dd") -> None:
        raw_hex = secrets.token_hex(16)
        if mode == "dd":
            secret = "dd" + raw_hex
        elif mode == "ee":
            domain = "google.com"
            secret = "ee" + raw_hex + domain.encode("utf-8").hex()
        else:
            secret = raw_hex
        self.tg_proxy_secret_var.set(secret)
        self._save_settings()
        try:
            self.clipboard_clear()
            self.clipboard_append(secret)
            self.update()
            self._append_log(f"[TG] Сгенерирован секрет ({mode}, {len(secret)} симв.) и скопирован в буфер.")
        except Exception:
            self._append_log(f"[TG] Сгенерирован секрет ({mode}, {len(secret)} симв.).")

    def _resolve_log_autosave_dir(self) -> Path:
        raw = self.log_autosave_path_var.get().strip() or str(self.base_dir / "logs")
        p = Path(raw)
        if p.suffix.lower() in (".txt", ".log"):
            return p.parent
        return p

    def _browse_log_autosave_path(self) -> None:
        cur_dir = self._resolve_log_autosave_dir()
        initial = str(cur_dir if cur_dir.exists() else self.base_dir)
        target = filedialog.askdirectory(
            parent=self,
            title="Выберите папку для сохранения логов",
            initialdir=initial,
        )
        if target:
            self.log_autosave_path_var.set(str(Path(target)))
            self._save_settings()
            self._append_log(f"[LOG] Папка сохранения логов изменена: {target}")

    def _open_log_autosave_folder(self) -> None:
        target_dir = self._resolve_log_autosave_dir()
        if not target_dir.exists():
            try:
                target_dir.mkdir(parents=True, exist_ok=True)
            except OSError:
                target_dir = self.base_dir
        try:
            if os.name == "nt":
                os.startfile(str(target_dir))
            else:
                subprocess.Popen(["xdg-open", str(target_dir)])
        except OSError as exc:
            messagebox.showerror("Папка логов", f"Не удалось открыть папку:\n{exc}", parent=self)

    def _save_log_on_close(self) -> None:
        if not getattr(self, "log_autosave_enabled_var", None) or not self.log_autosave_enabled_var.get():
            return
        if not self._log_entries:
            return
        try:
            target_dir = self._resolve_log_autosave_dir()
            target_dir.mkdir(parents=True, exist_ok=True)
            # Формат имени: дата-месяц-год_время(до секунд).txt (в Windows символ / и : запрещены в именах файлов)
            filename = time.strftime("%d-%m-%Y_%H-%M-%S") + ".txt"
            log_file = target_dir / filename
            log_file.write_text("\n".join(self._log_entries) + "\n", encoding="utf-8", errors="replace")
        except OSError:
            pass

    def _bind_hotkeys(self) -> None:
        # Используем единый обработчик KeyPress по keycode (не зависит от раскладки RU/EN)
        self.bind_all("<KeyPress>", self._on_global_keypress, add="+")
        self.bind_all("<F5>", lambda _e: self._hotkey_restart(), add="+")
        self.bind_all("<F9>", lambda _e: self._hotkey_start_stop(), add="+")
        self.bind_all("<Escape>", lambda _e: self._on_escape(), add="+")

    def _on_global_keypress(self, event: tk.Event):
        # Не перехватываем нажатия без Ctrl (кроме F5/F9/Esc — они привязаны отдельно)
        ctrl = bool(event.state & 0x0004)
        if not ctrl:
            return None
        shift = bool(event.state & 0x0001)
        kc = getattr(event, "keycode", 0)
        ks = (getattr(event, "keysym", "") or "").lower()

        # Windows virtual-key codes (работают и на русской, и на английской раскладке)
        if shift:
            if kc == 67 or ks == "c":       # Ctrl + Shift + C
                return self._hotkey_copy_log()
            if kc == 83 or ks == "s":       # Ctrl + Shift + S
                return self._hotkey_export_log()
            return None

        if kc == 83 or ks == "s":           # Ctrl + S
            return self._hotkey_start_stop()
        if kc == 82 or ks == "r":           # Ctrl + R
            return self._hotkey_restart()
        if kc == 76 or ks == "l":           # Ctrl + L
            return self._hotkey_clear_log()
        if kc == 77 or ks == "m":           # Ctrl + M
            return self._hotkey_toggle_drawer()
        if kc == 71 or ks == "g":           # Ctrl + G
            return self._hotkey_gen_secret()
        if kc == 75 or ks == "k":           # Ctrl + K
            return self._on_ctrl_k()
        if kc == 70 or ks == "f":           # Ctrl + F
            return self._hotkey_find()
        return None

    def _hotkey_clear_log(self) -> str:
        self.clear_log()
        return "break"

    def _hotkey_copy_log(self) -> str:
        self.copy_log()
        return "break"

    def _hotkey_export_log(self) -> str:
        self._export_log_to_file(self)
        return "break"

    def _hotkey_toggle_drawer(self) -> str:
        self.toggle_custom_drawer()
        return "break"

    def _hotkey_gen_secret(self) -> str:
        self._generate_tg_secret("dd")
        return "break"

    def _hotkey_find(self) -> str:
        if hasattr(self, "log_text") and self.log_text.winfo_exists():
            self.log_text.focus_set()
            self.log_text.event_generate("<Control-f>")
        return "break"

    def _hotkey_start_stop(self) -> str:
        if self._is_winws2_running():
            self.stop_process()
        else:
            self.start_process()
        return "break"

    def _hotkey_restart(self) -> str:
        self._restart_winws2_process(self)
        return "break"

    def _copy_tg_proxy_link(self, parent: Optional[tk.Misc] = None) -> None:
        link = self._build_tg_proxy_link()
        try:
            self.clipboard_clear()
            self.clipboard_append(link)
            self.update()
            self._append_log(f"[TG] Ссылка на прокси скопирована: {link}")
            messagebox.showinfo("Ссылка прокси", f"Ссылка скопирована в буфер обмена:\n{link}", parent=parent or self)
        except Exception as exc:
            messagebox.showerror("Ссылка прокси", f"Не удалось скопировать ссылку:\n{exc}", parent=parent or self)

    # ------------------------- QR-код (работает без библиотек) -------------------------
    def _show_tg_proxy_qr(self, parent: Optional[tk.Misc] = None) -> None:
        link = self._build_tg_proxy_link()
        try:
            matrix = build_qr_matrix(link)
        except Exception as exc:
            messagebox.showerror("QR-код", f"Не удалось построить QR-код:\n{exc}", parent=parent or self)
            return

        mode = self.tg_proxy_mode_var.get().strip() or "tgws-proxy"
        host = self.tg_proxy_host_var.get().strip() or "127.0.0.1"
        port = self.tg_proxy_port_var.get().strip() or "1080"

        dlg = ctk.CTkToplevel(self, fg_color=COLORS["bg"])
        dlg.title("QR-код TG WS прокси")
        self._apply_app_icon(dlg)
        dlg.transient(self)
        dlg_w, dlg_h = self._s(440), self._s(640)
        x = self.winfo_rootx() + max(20, (self.winfo_width() - dlg_w) // 2)
        y = self.winfo_rooty() + max(20, (self.winfo_height() - dlg_h) // 2)
        dlg.geometry(f"{dlg_w}x{dlg_h}+{x}+{y}")
        dlg.minsize(self._s(400), self._s(580))
        dlg.after(80, lambda: dlg.grab_set() if dlg.winfo_exists() else None)

        outer = ctk.CTkFrame(dlg, fg_color="transparent")
        outer.pack(fill="both", expand=True, padx=self._s(20), pady=self._s(18))
        ctk.CTkLabel(outer, text="📱 QR-код для Telegram", text_color=COLORS["text"],
                     font=self._font(14, "bold")).pack(anchor="w")
        ctk.CTkLabel(
            outer,
            text=(f"Режим: {mode}  ·  {host}:{port}\n"
                  "Отсканируйте QR-код камерой телефона — Telegram предложит подключиться к прокси.\n"
                  f"Генератор: {qr_engine_name()}"),
            text_color=COLORS["text_muted"], font=self._font(9), justify="left",
            anchor="w", wraplength=self._s(390),
        ).pack(anchor="w", pady=(self._s(3), self._s(12)))

        qr_card = RoundedCard(outer, bg_color="#FFFFFF", border_color=COLORS["border"],
                              parent_bg=COLORS["bg"], radius=self._s(14),
                              padx=self._s(14), pady=self._s(14))
        qr_card.pack(pady=(0, self._s(12)))

        if PIL_AVAILABLE:
            pil_img = qr_to_pil(matrix, scale=10, border=4)
            ctk_img = ctk.CTkImage(light_image=pil_img, dark_image=pil_img,
                                   size=(self._s(280), self._s(280)))
            ctk.CTkLabel(qr_card.inner, image=ctk_img, text="").pack()
            dlg._qr_ctk_ref = ctk_img
        else:
            photo = qr_to_photo(matrix, scale=max(4, self._s(7)), border=4)
            tk.Label(qr_card.inner, image=photo, bg="#FFFFFF", bd=0, highlightthickness=0).pack()
            dlg._qr_photo_ref = photo

        ctk.CTkLabel(outer, text=link, text_color=COLORS["text_muted"],
                     font=("Consolas", self._f(8)), justify="left", anchor="w",
                     wraplength=self._s(390)).pack(anchor="w", fill="x", pady=(0, self._s(12)))

        def _save_png() -> None:
            target = filedialog.asksaveasfilename(
                parent=dlg, title="Сохранить QR-код как PNG", initialdir=str(self.base_dir),
                initialfile="tg_ws_proxy_qr.png", defaultextension=".png",
                filetypes=[("PNG image (*.png)", "*.png"), ("All files", "*.*")],
            )
            if not target:
                return
            try:
                if PIL_AVAILABLE:
                    qr_to_pil(matrix, scale=24, border=4).save(target, format="PNG")
                else:
                    big = qr_to_photo(matrix, scale=20, border=4)
                    big.write(target, format="png")
                    dlg._qr_save_ref = big
                self._append_log(f"[TG] QR-код сохранён: {target}")
                messagebox.showinfo("QR-код", f"QR-код сохранён:\n{target}", parent=dlg)
            except Exception as exc:
                messagebox.showerror("QR-код", f"Не удалось сохранить PNG:\n{exc}", parent=dlg)

        footer = ctk.CTkFrame(outer, fg_color="transparent")
        footer.pack(fill="x", pady=(0, self._s(8)))
        RoundedButton(footer, text="📋 Копировать ссылку", command=lambda: self._copy_tg_proxy_link(dlg),
                      bg_color=COLORS["secondary"], hover_color=COLORS["secondary_hover"],
                      pressed_color=COLORS["secondary_pressed"], border_color=COLORS["border"],
                      radius=self._s(10), padx=self._s(12), pady=self._s(8),
                      font=("Segoe UI", self._f(9)), parent_bg=COLORS["bg"]).pack(side="left", padx=(0, self._s(8)))
        RoundedButton(footer, text="💾 Сохранить PNG", command=_save_png,
                      bg_color=COLORS["accent"], hover_color=COLORS["accent_hover"],
                      pressed_color=COLORS["accent_pressed"], radius=self._s(10),
                      padx=self._s(12), pady=self._s(8),
                      font=("Segoe UI", self._f(9), "bold"), parent_bg=COLORS["bg"]).pack(side="left")
        RoundedButton(footer, text="Закрыть", command=dlg.destroy,
                      bg_color=COLORS["secondary"], hover_color=COLORS["secondary_hover"],
                      pressed_color=COLORS["secondary_pressed"], border_color=COLORS["border"],
                      radius=self._s(10), padx=self._s(12), pady=self._s(8),
                      font=("Segoe UI", self._f(9)), parent_bg=COLORS["bg"]).pack(side="right")

        self._append_log(f"[TG] QR-код ссылки прокси открыт ({mode}, {host}:{port}; {qr_engine_name()}).")
        self._fade_in_window(dlg, target_alpha=1.0, step=0.2)

    # ------------------------- Установщик зависимостей (по кнопке) -------------------------
    def _maybe_autoinstall_qr(self) -> None:
        if QR_LIB_AVAILABLE:
            return
        if not self.qr_auto_install_var.get():
            return
        self._append_log("[QR] Включена автоустановка библиотек — открываю установщик.")
        self._open_dependency_installer(self)

    def _open_dependency_installer(self, parent: Optional[tk.Misc] = None) -> None:
        if self._dep_win is not None and self._dep_win.winfo_exists():
            self._dep_win.lift()
            self._dep_win.focus_set()
            return
        if self._dep_busy:
            messagebox.showinfo("Установка", "Установка уже выполняется.", parent=parent or self)
            return
        if not acquire_bootstrap_lock():
            messagebox.showinfo("Установка",
                                "Установщик уже запущен в другом процессе.\nДождитесь его завершения.",
                                parent=parent or self)
            return

        dlg = ctk.CTkToplevel(self, fg_color=COLORS["bg"])
        dlg.title("Установка Python / pip / qrcode")
        self._apply_app_icon(dlg)
        dlg.transient(self)
        dlg.geometry(f"{self._s(680)}x{self._s(520)}")
        dlg.minsize(self._s(600), self._s(440))
        self._dep_win = dlg
        self._dep_busy = True

        outer = ctk.CTkFrame(dlg, fg_color="transparent")
        outer.pack(fill="both", expand=True, padx=self._s(18), pady=self._s(16))
        ctk.CTkLabel(outer, text="📦 Установка зависимостей (необязательно)",
                     text_color=COLORS["text"], font=self._font(14, "bold")).pack(anchor="w")
        ctk.CTkLabel(
            outer,
            text=("QR-код уже работает встроенным генератором — установка не обязательна.\n"
                  "Здесь ставится системный Python (если его нет), затем pip и библиотеки qrcode + Pillow.\n"
                  "В EXE-сборке поставленные пакеты внутрь exe не попадают — для этого пересоберите exe\n"
                  "с флагом --hidden-import qrcode."),
            text_color=COLORS["text_muted"], font=self._font(9), justify="left",
            anchor="w", wraplength=self._s(630),
        ).pack(anchor="w", pady=(self._s(4), self._s(10)))

        log_box = ctk.CTkFrame(outer, fg_color=COLORS["input_bg"], corner_radius=self._s(10),
                               border_width=1, border_color=COLORS["border"])
        log_box.pack(fill="both", expand=True)
        log_text = tk.Text(log_box, bg=COLORS["input_bg"], fg=COLORS["text"],
                           insertbackground=COLORS["text"], relief="flat", bd=0,
                           highlightthickness=0, padx=self._s(10), pady=self._s(8),
                           font=("Consolas", self._f(9)), wrap="word", state="disabled")
        log_scroll = ctk.CTkScrollbar(log_box, orientation="vertical", command=log_text.yview,
                                      button_color=COLORS["surface_alt"],
                                      button_hover_color=COLORS["border_focus"],
                                      fg_color="transparent", width=self._s(12))
        log_text.configure(yscrollcommand=lambda a, b: log_scroll.set(float(a), float(b)))
        log_text.pack(side="left", fill="both", expand=True, padx=(self._s(4), 0), pady=self._s(4))
        log_scroll.pack(side="right", fill="y", padx=(0, self._s(4)), pady=self._s(6))

        status_var = tk.StringVar(value="Подготовка...")
        ctk.CTkLabel(outer, textvariable=status_var, text_color=COLORS["accent_hover"],
                     font=self._font(9, "bold"), anchor="w", justify="left",
                     wraplength=self._s(630)).pack(anchor="w", fill="x", pady=(self._s(10), self._s(8)))

        footer = ctk.CTkFrame(outer, fg_color="transparent")
        footer.pack(fill="x")

        def _append(text: str) -> None:
            def _do() -> None:
                if not log_text.winfo_exists():
                    return
                log_text.configure(state="normal")
                log_text.insert("end", text + "\n")
                log_text.see("end")
                log_text.configure(state="disabled")
            try:
                self.after(0, _do)
            except Exception:
                pass

        def _status(text: str) -> None:
            try:
                self.after(0, lambda: status_var.set(text) if dlg.winfo_exists() else None)
            except Exception:
                pass

        def _close() -> None:
            if self._dep_busy:
                if not messagebox.askyesno("Установка идёт",
                                           "Установка ещё выполняется.\nЗакрыть окно и прервать процесс?",
                                           parent=dlg):
                    return
            self._dep_busy = False
            self._dep_win = None
            release_bootstrap_lock()
            try:
                dlg.destroy()
            except Exception:
                pass

        RoundedButton(footer, text="Закрыть", command=_close,
                      bg_color=COLORS["secondary"], hover_color=COLORS["secondary_hover"],
                      pressed_color=COLORS["secondary_pressed"], border_color=COLORS["border"],
                      radius=self._s(10), padx=self._s(16), pady=self._s(8),
                      font=("Segoe UI", self._f(9)), parent_bg=COLORS["bg"]).pack(side="right")
        dlg.protocol("WM_DELETE_WINDOW", _close)

        def _finish(ok: bool, message: str) -> None:
            global qrcode, QR_LIB_AVAILABLE
            self._dep_busy = False
            release_bootstrap_lock()
            if ok and not IS_FROZEN:
                try:
                    importlib.invalidate_caches()
                    import qrcode as _q
                    qrcode = _q
                    QR_LIB_AVAILABLE = True
                    _append("[OK] Библиотека qrcode подхвачена текущим процессом.")
                except Exception:
                    pass
            _status(("✅ " if ok else "⚠ ") + message)
            self._append_log(f"[QR] Установка зависимостей: {'успех' if ok else 'не завершена'} — {message}")

        def _worker() -> None:
            try:
                _append(f"[INFO] Режим: {'EXE-сборка' if IS_FROZEN else 'Python-скрипт'}")
                _status("Поиск настоящего Python...")
                py = find_real_python(_append)
                if py is None:
                    _status("Python не найден — скачиваю установщик (~27 МБ)...")
                    py = download_and_install_python(_append)
                if py is None:
                    _finish(False, "Python найти/установить не удалось. QR работает встроенным генератором.")
                    return
                _status("Проверяю pip...")
                if not ensure_pip(py, _append):
                    _finish(False, "pip установить не удалось. QR работает встроенным генератором.")
                    return
                _status("Ставлю qrcode и Pillow...")
                if not pip_install_libs(py, _append):
                    _finish(False, "Библиотеки не установились (нет сети?). QR работает встроенным генератором.")
                    return
                if IS_FROZEN:
                    _finish(True, "Готово. Пакеты в системном Python; для exe пересоберите с --hidden-import qrcode.")
                else:
                    _finish(True, "Готово: qrcode и Pillow установлены.")
            except Exception as exc:
                _append(f"[ERROR] {exc}")
                _finish(False, f"Ошибка: {exc}")

        threading.Thread(target=_worker, daemon=True).start()
        self._fade_in_window(dlg, target_alpha=1.0, step=0.2)

    # ------------------------- Поиск путей -------------------------
    def _find_default_preset(self) -> Path:
        candidates = [self.base_dir / "preset.txt", self.base_dir / "presets.txt", self.base_dir / "config.txt"]
        for c in candidates:
            if c.exists():
                return c
        return candidates[0]

    def _find_default_exe(self) -> Path:
        candidates = [self.base_dir / "winws2.exe", self.base_dir / "bin" / "winws2.exe",
                      self.base_dir.parent / "winws2.exe"]
        for c in candidates:
            if c.exists():
                return c
        return candidates[0]

    def _find_default_lua_root(self) -> Path:
        for root in (self.base_dir, self.base_dir.parent):
            if (root / "lua" / "zapret-lib.lua").exists() or (root / "lua").is_dir():
                return root
        return self.base_dir

    def _find_default_list(self) -> Optional[Path]:
        for c in (self.base_dir / "lists.txt", self.base_dir / "list.txt",
                  self.base_dir / "lists" / "list.txt", self.base_dir.parent / "lists.txt"):
            if c.exists():
                return c
        return None

    def _resolve_lua_cwd(self) -> Path:
        raw = self.lua_dir_var.get().strip().strip('"')
        if raw:
            p = Path(raw)
            chosen = p if p.is_absolute() else (self.base_dir / p)
            if chosen.name.lower() == "lua" and not (chosen / "lua").is_dir():
                if (chosen / "zapret-lib.lua").exists() or chosen.parent.is_dir():
                    return chosen.parent
            return chosen
        exe_path = Path(self.exe_var.get().strip().strip('"'))
        if exe_path.is_file():
            if (exe_path.parent / "lua").is_dir():
                return exe_path.parent
            if (exe_path.parent.parent / "lua").is_dir():
                return exe_path.parent.parent
        return self.base_dir

    def _parse_list_paths(self) -> list[Path]:
        raw = self.list_var.get().strip()
        if not raw:
            return []
        work_dir = self._resolve_lua_cwd()
        paths: list[Path] = []
        for chunk in raw.replace(";", ",").split(","):
            cleaned = chunk.strip().strip('"')
            if not cleaned:
                continue
            p = Path(cleaned)
            if p.is_absolute():
                paths.append(p)
            elif (work_dir / p).is_file():
                paths.append((work_dir / p).resolve())
            else:
                paths.append((self.base_dir / p).resolve())
        return paths

    def _parse_multi_paths(self, raw_str: str) -> list[Path]:
        if not raw_str.strip():
            return []
        result: list[Path] = []
        for chunk in raw_str.replace(";", ",").split(","):
            cleaned = chunk.strip().strip('"')
            if cleaned:
                p = Path(cleaned)
                result.append(p if p.is_absolute() else (self.base_dir / p).resolve())
        return result

    # ------------------------- Диалоги и файлы -------------------------
    def _browse_preset_dir(self) -> None:
        chosen = filedialog.askdirectory(
            title="Выберите папку с пресетами",
            initialdir=self.preset_dir_var.get().strip() or str(self.base_dir),
        )
        if chosen:
            self.preset_dir_var.set(str(Path(chosen)))
            self._append_log(f"[INFO] Выбрана папка пресетов: {chosen}")
            self._open_item_picker_modal("presets")

    def _find_lists_directories(self) -> list[Path]:
        candidates: list[Path] = []
        raw_exe = self.exe_var.get().strip().strip('"')
        if raw_exe:
            ep = Path(raw_exe)
            if ep.parent.exists():
                candidates.extend([ep.parent / "lists", ep.parent.parent / "lists", ep.parent])
        raw_lua = self.lua_dir_var.get().strip().strip('"')
        if raw_lua:
            lp = Path(raw_lua)
            if lp.exists():
                candidates.extend([lp / "lists", lp.parent / "lists", lp])
        candidates.extend([self.base_dir / "lists", self.base_dir.parent / "lists", self.base_dir])
        found: list[Path] = []
        seen: set[Path] = set()
        for d in candidates:
            try:
                rd = d.resolve()
            except OSError:
                continue
            if rd in seen or not rd.is_dir():
                continue
            seen.add(rd)
            if any(rd.glob("*.txt")):
                found.append(rd)
        return found

    def _find_and_pick_lists_folder(self) -> None:
        found = self._find_lists_directories()
        if found:
            lists_dirs = [d for d in found if d.name.lower() == "lists"]
            target_dir = lists_dirs[0] if lists_dirs else found[0]
            self._append_log(f"[INFO] Найдена папка со списками доменов: {target_dir}")
            self._open_item_picker_modal("lists", override_dir=target_dir)
            return
        chosen = filedialog.askdirectory(
            title="Папка lists не найдена автоматически — выберите папку со списками (.txt)",
            initialdir=str(self.base_dir),
        )
        if chosen:
            p = Path(chosen)
            self._append_log(f"[INFO] Выбрана папка со списками доменов: {p}")
            self._open_item_picker_modal("lists", override_dir=p)

    def _browse_exe(self) -> None:
        chosen = filedialog.askopenfilename(
            title="Выберите winws2.exe", initialdir=str(self.base_dir),
            filetypes=[("Executable files (*.exe)", "*.exe"), ("All files", "*.*")],
        )
        if chosen:
            exe_path = Path(chosen)
            self.exe_var.set(str(exe_path))
            if (exe_path.parent / "lua").is_dir():
                self.lua_dir_var.set(str(exe_path.parent))
            elif (exe_path.parent.parent / "lua").is_dir():
                self.lua_dir_var.set(str(exe_path.parent.parent))

    def _browse_lua_dir(self) -> None:
        chosen = filedialog.askdirectory(
            title="Выберите папку с Lua (корневую папку или папку lua)",
            initialdir=str(self._resolve_lua_cwd()),
        )
        if chosen:
            self.lua_dir_var.set(str(Path(chosen)))
            self._append_log(f"[INFO] Рабочая директория Lua: {self._resolve_lua_cwd()}")

    def _open_text_file_with_system(self, path: Path, missing_title: str) -> None:
        if not path.exists():
            try:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("", encoding="utf-8")
            except OSError as exc:
                messagebox.showerror(missing_title, f"Не удалось создать файл:\n{exc}")
                return
        try:
            if os.name == "nt":
                os.startfile(str(path))
            else:
                subprocess.Popen(["xdg-open", str(path)])
        except OSError as exc:
            messagebox.showerror("Ошибка открытия", f"Не удалось открыть файл:\n{exc}")

    def _open_current_preset_file(self) -> None:
        selected = self._parse_multi_paths(self.selected_presets_var.get())
        if selected:
            self._open_text_file_with_system(selected[0], "Файл пресета")
            return
        raw = self.preset_var.get().strip().strip('"')
        path = Path(raw) if raw else self._find_default_preset()
        if not path.is_absolute():
            path = (self.base_dir / path).resolve()
        self.preset_var.set(str(path))
        self._open_text_file_with_system(path, "Файл пресета")

    def _open_current_list_file(self) -> None:
        paths = self._parse_list_paths()
        if paths:
            self._open_text_file_with_system(paths[0], "Файл списка")
            return
        default_path = self.base_dir / "lists.txt"
        self.list_var.set(str(default_path))
        self._open_text_file_with_system(default_path, "Файл списка")

    def _open_base_dir(self) -> None:
        try:
            if os.name == "nt":
                os.startfile(str(self.base_dir))
            else:
                subprocess.Popen(["xdg-open", str(self.base_dir)])
        except OSError as exc:
            messagebox.showerror("Ошибка", f"Не удалось открыть папку:\n{exc}")

    # ------------------------- Пресеты -------------------------
    def _extract_args_from_preset_file(self, preset_path: Path) -> str:
        raw_text = preset_path.read_text(encoding="utf-8", errors="replace")
        tokens: list[str] = []
        for raw_line in raw_text.splitlines():
            line = raw_line.strip()
            if not line or line.startswith(("#", ";", "//", "::")):
                continue
            if line.lower().startswith(("rem ", "@echo", "echo ", "chcp ", "cd ", "pushd ",
                                        "popd", "pause", "exit", "goto ", ":")):
                continue
            line = line.rstrip("^`\\").strip()
            if not line:
                continue
            line_tokens = shlex.split(line, posix=False)
            if not line_tokens:
                continue
            first_clean = line_tokens[0].strip('"').lower()
            if first_clean in ("start", "cmd", "cmd.exe"):
                winws_idx = next((i for i, t in enumerate(line_tokens)
                                  if t.strip('"').lower().endswith("winws2.exe")), -1)
                if winws_idx != -1:
                    line_tokens = line_tokens[winws_idx + 1:]
            elif first_clean.endswith("winws2.exe"):
                line_tokens = line_tokens[1:]
            tokens.extend(line_tokens)
        return " ".join(tokens)

    def _apply_combined_presets(self, preset_paths: list[Path]) -> None:
        if not preset_paths:
            self.selected_presets_var.set("")
            return
        self.selected_presets_var.set(", ".join(str(p) for p in preset_paths))
        self.preset_var.set(str(preset_paths[0]))
        combined: list[str] = []
        names: list[str] = []
        for p in preset_paths:
            if not p.is_file():
                continue
            try:
                extracted = self._extract_args_from_preset_file(p)
                if extracted:
                    combined.append(extracted)
                    names.append(p.name)
            except OSError as exc:
                self._append_log(f"[WARN] Не удалось прочитать пресет {p.name}: {exc}")
        if combined:
            merged = " --new ".join(combined)
            self.args_var.set(merged)
            if hasattr(self, "args_text") and self.args_text.winfo_exists():
                self.args_text.delete("1.0", "end")
                self.args_text.insert("1.0", merged)
            self._append_log(f"[INFO] Объединено пресетов ({len(names)}): {', '.join(names)}")
            if hasattr(self, "pulse_viz") and self.pulse_viz.winfo_exists():
                self.pulse_viz._render()

    def _load_preset_from_file(self, silent: bool = False) -> None:
        selected = self._parse_multi_paths(self.selected_presets_var.get())
        if len(selected) > 1:
            self._apply_combined_presets(selected)
            return
        raw = self.preset_var.get().strip().strip('"')
        preset_path = Path(raw) if raw else self._find_default_preset()
        if not preset_path.is_absolute():
            preset_path = (self.base_dir / preset_path).resolve()
        if not preset_path.is_file():
            if not silent:
                messagebox.showwarning(
                    "Пресет не найден",
                    f"Файл пресета не найден:\n{preset_path}\n\n"
                    "Создайте файл preset.txt рядом с лаунчером или выберите другой файл.",
                )
            return
        try:
            parsed = self._extract_args_from_preset_file(preset_path)
            self.args_var.set(parsed)
            if hasattr(self, "args_text") and self.args_text.winfo_exists():
                self.args_text.delete("1.0", "end")
                self.args_text.insert("1.0", parsed)
            self._append_log(f"[INFO] Загружен пресет: {preset_path.name}")
        except OSError as exc:
            if not silent:
                messagebox.showerror("Ошибка чтения пресета", f"Не удалось прочитать файл:\n{exc}")

    def _open_item_picker_modal(self, mode: str, override_dir: Optional[Path] = None) -> None:
        is_presets = mode == "presets"
        title = "Выбор пресетов (можно несколько)" if is_presets else "Выбор листов доменов (можно несколько)"
        if is_presets:
            base_folder = Path(self.preset_dir_var.get().strip().strip('"') or str(self.base_dir))
            if not base_folder.is_dir():
                base_folder = self.base_dir
            candidates = sorted(
                [p for p in base_folder.iterdir()
                 if p.is_file() and p.suffix.lower() in (".txt", ".bat", ".cmd", ".conf")],
                key=lambda x: x.name.lower(),
            )
            current_selected = {p.resolve() for p in self._parse_multi_paths(self.selected_presets_var.get())}
            if not current_selected and self.preset_var.get().strip():
                p0 = Path(self.preset_var.get().strip().strip('"'))
                if p0.is_file():
                    current_selected.add(p0.resolve())
        else:
            if override_dir is not None and override_dir.is_dir():
                base_folder = override_dir.resolve()
            else:
                found = self._find_lists_directories()
                lists_dirs = [d for d in found if d.name.lower() == "lists"]
                if lists_dirs:
                    base_folder = lists_dirs[0]
                elif found:
                    base_folder = found[0]
                else:
                    existing = self._parse_list_paths()
                    base_folder = (existing[0].parent
                                   if existing and existing[0].parent.is_dir() else self.base_dir)
            candidates = sorted([p for p in base_folder.iterdir() if p.is_file() and p.suffix.lower() == ".txt"],
                                key=lambda x: x.name.lower())
            current_selected = {p.resolve() for p in self._parse_list_paths()}

        dlg = ctk.CTkToplevel(self, fg_color=COLORS["bg"])
        dlg.title(title)
        self._apply_app_icon(dlg)
        dlg.transient(self)
        dlg_w, dlg_h = self._s(620), self._s(580)
        x = self.winfo_rootx() + max(20, (self.winfo_width() - dlg_w) // 2)
        y = self.winfo_rooty() + max(20, (self.winfo_height() - dlg_h) // 2)
        dlg.geometry(f"{dlg_w}x{dlg_h}+{x}+{y}")
        dlg.minsize(self._s(540), self._s(480))
        dlg.after(80, lambda: dlg.grab_set() if dlg.winfo_exists() else None)

        outer = ctk.CTkFrame(dlg, fg_color="transparent")
        outer.pack(fill="both", expand=True, padx=self._s(20), pady=self._s(18))
        ctk.CTkLabel(outer, text=title, text_color=COLORS["text"], font=self._font(14, "bold")).pack(anchor="w")
        ctk.CTkLabel(outer, text=f"Папка: {base_folder}", text_color=COLORS["text_muted"],
                     font=self._font(9)).pack(anchor="w", pady=(self._s(2), self._s(10)))
        search_var = tk.StringVar()
        RoundedEntry(outer, textvariable=search_var, parent_bg=COLORS["bg"], radius=self._s(10),
                     height=self._s(38), font=("Segoe UI", self._f(10))).pack(fill="x", pady=(0, self._s(12)))
        list_card = RoundedCard(outer, bg_color=COLORS["surface"], border_color=COLORS["border"],
                                parent_bg=COLORS["bg"], radius=self._s(14), padx=self._s(10), pady=self._s(10))
        list_card.pack(fill="both", expand=True, pady=(0, self._s(12)))
        area = ScrollArea(self, list_card.inner, COLORS["surface"])
        area.host.pack(fill="both", expand=True)
        rows_frame = area.inner
        all_paths: list[Path] = list(candidates)
        resolved_set = {c.resolve() for c in all_paths}
        for p in sorted(current_selected, key=lambda item: item.name.lower()):
            if p not in resolved_set and p.is_file():
                all_paths.append(p)
        check_vars: dict[Path, tk.BooleanVar] = {
            p.resolve(): tk.BooleanVar(value=(p.resolve() in current_selected)) for p in all_paths
        }

        def _render_rows(*_args) -> None:
            for ch in list(rows_frame.winfo_children()):
                ch.destroy()
            q = search_var.get().strip().lower()
            shown = 0
            for p in all_paths:
                rp = p.resolve()
                if q and q not in p.name.lower():
                    continue
                shown += 1
                row = ctk.CTkFrame(rows_frame, fg_color="transparent")
                row.pack(fill="x", pady=self._s(2), padx=self._s(4))
                ctk.CTkCheckBox(
                    row, text=p.name, variable=check_vars[rp], fg_color=COLORS["accent"],
                    hover_color=COLORS["accent_hover"], border_color=COLORS["border"],
                    checkmark_color="#FFFFFF", text_color=COLORS["text"], font=self._font(10),
                    checkbox_width=self._s(18), checkbox_height=self._s(18),
                    corner_radius=self._s(5), border_width=2,
                ).pack(side="left", fill="x", expand=True)
                try:
                    size_kb = max(1, p.stat().st_size // 1024)
                except OSError:
                    size_kb = 0
                ctk.CTkLabel(row, text=f"{size_kb} КБ", text_color=COLORS["text_muted"],
                             font=self._font(8)).pack(side="right", padx=(0, self._s(6)))
            if shown == 0:
                ctk.CTkLabel(rows_frame, text="Файлы не найдены.", text_color=COLORS["text_muted"],
                             font=self._font(10)).pack(pady=self._s(16))
            area.bind_tree()
            self.after_idle(area.sync)

        search_var.trace_add("write", _render_rows)
        _render_rows()

        def _add_more_files() -> None:
            picked = filedialog.askopenfilenames(
                parent=dlg, title="Добавить файлы", initialdir=str(base_folder),
                filetypes=[("Text/Preset files", "*.txt *.bat *.cmd *.conf"), ("All files", "*.*")],
            )
            for item in picked:
                rp = Path(item).resolve()
                if rp not in check_vars:
                    all_paths.append(rp)
                    check_vars[rp] = tk.BooleanVar(value=True)
                else:
                    check_vars[rp].set(True)
            _render_rows()

        def _clear_all() -> None:
            for v in check_vars.values():
                v.set(False)

        def _apply_selection() -> None:
            chosen = [rp for rp, v in check_vars.items() if v.get()]
            if is_presets:
                self._apply_combined_presets(chosen)
            else:
                joined = ", ".join(str(p) for p in chosen)
                self.selected_lists_var.set(joined)
                self.list_var.set(joined)
                self._append_log(f"[INFO] Выбрано списков доменов: {len(chosen)}")
                if hasattr(self, "pulse_viz") and self.pulse_viz.winfo_exists():
                    self.pulse_viz._render()
            self._save_settings()
            dlg.destroy()

        footer = ctk.CTkFrame(outer, fg_color="transparent")
        footer.pack(fill="x")
        RoundedButton(footer, text="+ Добавить файл...", command=_add_more_files,
                      bg_color=COLORS["secondary"], hover_color=COLORS["secondary_hover"],
                      pressed_color=COLORS["secondary_pressed"], border_color=COLORS["border"],
                      radius=self._s(10), padx=self._s(12), pady=self._s(8),
                      font=("Segoe UI", self._f(9)), parent_bg=COLORS["bg"]).pack(side="left", padx=(0, self._s(8)))
        RoundedButton(footer, text="Снять всё", command=_clear_all,
                      bg_color=COLORS["secondary"], hover_color=COLORS["secondary_hover"],
                      pressed_color=COLORS["secondary_pressed"], border_color=COLORS["border"],
                      radius=self._s(10), padx=self._s(12), pady=self._s(8),
                      font=("Segoe UI", self._f(9)), parent_bg=COLORS["bg"]).pack(side="left")
        RoundedButton(footer, text="Применить", command=_apply_selection,
                      bg_color=COLORS["accent"], hover_color=COLORS["accent_hover"],
                      pressed_color=COLORS["accent_pressed"], radius=self._s(10),
                      padx=self._s(18), pady=self._s(8),
                      font=("Segoe UI", self._f(9), "bold"), parent_bg=COLORS["bg"]).pack(side="right")
        self._fade_in_window(dlg, target_alpha=1.0, step=0.2)

    # ------------------------- Команда запуска -------------------------
    def _build_command(self) -> list[str]:
        exe_raw = self.exe_var.get().strip().strip('"')
        if not exe_raw:
            raise ValueError("Укажите путь к исполняемому файлу winws2.exe.")
        exe_path = Path(exe_raw)
        if not exe_path.is_absolute():
            exe_path = (self.base_dir / exe_path).resolve()
        if not exe_path.is_file():
            raise FileNotFoundError(f"Файл не найден:\n{exe_path}")
        args_raw = (self.args_text.get("1.0", "end-1c").strip()
                    if (hasattr(self, "args_text") and self.args_text.winfo_exists())
                    else self.args_var.get().strip())
        if not args_raw:
            raise ValueError("Укажите аргументы запуска winws2.exe.")
        tokens = shlex.split(args_raw, posix=False)
        list_paths = self._parse_list_paths()
        has_hostlist = any(t.startswith("--hostlist=") or t == "--hostlist" for t in tokens)
        if list_paths and not has_hostlist:
            for lp in list_paths:
                if not lp.is_file():
                    raise FileNotFoundError(f"Файл списка не найден:\n{lp}")
                tokens.append(f"--hostlist={lp}")
        return [str(exe_path), *tokens]

    def _validate_lua_environment(self, work_dir: Path, cmd: list[str]) -> None:
        lua_init = work_dir / "lua" / "zapret-lib.lua"
        uses_lua = any(t.startswith("--lua-init") or "--lua-init" in t or ".lua" in t.lower()
                       for t in cmd[1:])
        if uses_lua and not lua_init.is_file():
            raise FileNotFoundError(
                f"Не найдена папка lua с базовой библиотекой:\n{lua_init}\n\n"
                "Укажите в поле «Папка с Lua» корневую папку zapret (где лежит папка lua)."
            )

    def start_process(self) -> None:
        if self.process and self.process.poll() is None:
            self._append_log("[INFO] Процесс уже запущен.")
            return
        try:
            cmd = self._build_command()
            work_dir = self._resolve_lua_cwd()
            self._validate_lua_environment(work_dir, cmd)
        except (ValueError, FileNotFoundError) as exc:
            messagebox.showerror("Ошибка запуска", str(exc))
            return
        self._stop_event.clear()
        self._append_log(f"[CMD] {' '.join(cmd)}")
        self._append_log(f"[CWD] {work_dir}")
        try:
            self.process = subprocess.Popen(cmd, cwd=str(work_dir), stdout=subprocess.PIPE,
                                            stderr=subprocess.STDOUT, text=True, encoding="utf-8",
                                            errors="replace", bufsize=1, **_hidden_kwargs())
        except OSError as exc:
            self.process = None
            self._refresh_status_ui(running=False)
            if getattr(exc, "winerror", None) == 740:
                messagebox.showerror(
                    "Требуются права администратора",
                    "Для запуска winws2.exe и драйвера WinDivert требуются права администратора.\n\n"
                    "Закройте лаунчер и запустите его от имени администратора.",
                )
            else:
                messagebox.showerror("Ошибка запуска процесса", f"Не удалось запустить процесс:\n{exc}")
            return
        self._refresh_status_ui(running=True)
        self._reader_thread = threading.Thread(target=self._read_output_loop, daemon=True)
        self._reader_thread.start()

    def _read_output_loop(self) -> None:
        proc = self.process
        if not proc or not proc.stdout:
            return
        try:
            for line in proc.stdout:
                if self._stop_event.is_set():
                    break
                cleaned = line.rstrip("\r\n")
                if cleaned:
                    self._append_log(cleaned)
        except Exception as exc:
            self._append_log(f"[ERROR] Ошибка чтения вывода: {exc}")
        finally:
            code = proc.poll()
            if code is None:
                try:
                    code = proc.wait(timeout=1)
                except Exception:
                    code = None
            if self.winfo_exists():
                self.after(0, lambda c=code: self._on_process_finished(c))

    def _on_process_finished(self, exit_code: Optional[int]) -> None:
        self.process = None
        self._refresh_status_ui(running=False)
        if exit_code is not None:
            self._append_log(f"[INFO] Процесс завершился с кодом: {exit_code}")

    def stop_process(self) -> None:
        proc = self.process
        if not proc or proc.poll() is not None:
            self.process = None
            self._refresh_status_ui(running=False)
            return
        self._stop_event.set()
        self._append_log("[INFO] Остановка процесса winws2.exe...")
        try:
            proc.terminate()
            proc.wait(timeout=3)
        except subprocess.TimeoutExpired:
            self._append_log("[WARN] Принудительное завершение (kill)...")
            proc.kill()
            proc.wait(timeout=2)
        except OSError as exc:
            self._append_log(f"[ERROR] Ошибка при остановке: {exc}")
        finally:
            self.process = None
            self._refresh_status_ui(running=False)

    def terminate_winws2_force(self, parent: Optional[tk.Misc] = None) -> None:
        self.stop_process()
        if os.name == "nt":
            try:
                subprocess.run(["taskkill", "/F", "/IM", "winws2.exe"], capture_output=True,
                               text=True, **_hidden_kwargs())
            except Exception:
                pass
        self._refresh_status_ui(running=False)
        self._append_log("[INFO] Работа winws2 завершена принудительно.")
        if parent is not None and parent.winfo_exists():
            messagebox.showinfo("winws2", "Работа winws2.exe полностью завершена.", parent=parent)

    # ------------------------- Журнал -------------------------
    def _set_log_level_filter(self, level_key: str) -> None:
        if level_key not in ("all", "warn_err", "tg_net"):
            level_key = "all"
        self.log_level_filter_var.set(level_key)
        labels = {"all": "Все", "warn_err": "Ошибки / WARN", "tg_net": "TG / Сеть"}
        seg = getattr(self, "_log_filter_seg", None)
        if seg is not None and seg.winfo_exists():
            seg.set(labels[level_key])
        self._rebuild_filtered_log()

    def _line_matches_level_filter(self, line: str) -> bool:
        mode = self.log_level_filter_var.get()
        if mode == "all":
            return True
        low = line.lower()
        if mode == "warn_err":
            return any(k in low for k in ("[error]", "[warn]", "error", "err", "fail",
                                          "exception", "denied", "warn", "не найден"))
        if mode == "tg_net":
            return any(k in low for k in ("[tg]", "[net]", "[dns]", "[qr]", "socks", "mtproto",
                                          "telegram", "proxy", "127.0.0.1"))
        return True

    def _update_log_counter(self) -> None:
        total = len(self._log_entries)
        if not hasattr(self, "log_text") or not self.log_text.winfo_exists():
            self.log_count_var.set(f"{total} строк")
            return
        raw = self.log_text.get("1.0", "end-1c")
        visible = len(raw.splitlines()) if raw else 0
        self.log_count_var.set(f"{total} строк" if visible == total else f"{visible} / {total}")

    def _rebuild_filtered_log(self) -> None:
        if not hasattr(self, "log_text") or not self.log_text.winfo_exists():
            return
        self.log_text.configure(state="normal")
        self.log_text.delete("1.0", "end")
        for line in self._log_entries:
            if self._line_matches_level_filter(line):
                tag = self._classify_log_tag(line)
                self.log_text.insert("end", line + "\n", tag) if tag else self.log_text.insert("end", line + "\n")
        self.log_text.see("end")
        self.log_text.configure(state="disabled")
        self._update_log_counter()

    def _should_hide_log_line(self, text: str) -> bool:
        if not self.log_hide_noise_var.get():
            return False
        low = text.lower()
        for tok in self.log_noise_patterns_var.get().replace(";", ",").split(","):
            pat = tok.strip().lower()
            if pat and pat in low:
                return True
        return False

    def _classify_log_tag(self, text: str) -> str:
        if not self.log_highlight_keywords_var.get():
            return ""
        low = text.lower()
        if any(k in low for k in ("[error]", "error", "err", "fail", "exception", "denied", "не найден")):
            return "log_err"
        if any(k in low for k in ("[warn]", "warn", "warning", "timeout")):
            return "log_warn"
        if any(k in low for k in ("[tg]", "[cmd]", "[cwd]", "[net]", "[dns]", "[qr]",
                                  "connected", "started", "успешно", "запущен")):
            return "log_ok"
        return ""

    def _rehighlight_existing_log(self) -> None:
        if not hasattr(self, "log_text") or not self.log_text.winfo_exists():
            return
        self.log_text.tag_configure("log_err", foreground=COLORS["danger"])
        self.log_text.tag_configure("log_warn", foreground=COLORS["warning"])
        self.log_text.tag_configure("log_ok", foreground=COLORS["success"])
        self._rebuild_filtered_log()

    def _append_log(self, text: str) -> None:
        def _write() -> None:
            if not self.winfo_exists() or self._should_hide_log_line(text):
                return
            line_out = text
            if self.log_timestamps_var.get():
                if not (len(text) >= 10 and text.startswith("[") and text[3:4] == ":" and text[6:7] == ":"):
                    line_out = f"[{time.strftime('%H:%M:%S')}] {text}"
            self._log_entries.append(line_out)
            if len(self._log_entries) > 5000:
                self._log_entries = self._log_entries[-5000:]
            if not hasattr(self, "log_text") or not self.log_text.winfo_exists():
                return
            if not self._line_matches_level_filter(line_out):
                self._update_log_counter()
                return
            self.log_text.tag_configure("log_err", foreground=COLORS["danger"])
            self.log_text.tag_configure("log_warn", foreground=COLORS["warning"])
            self.log_text.tag_configure("log_ok", foreground=COLORS["success"])
            tag = self._classify_log_tag(line_out)
            self.log_text.configure(state="normal")
            self.log_text.insert("end", line_out + "\n", tag) if tag else self.log_text.insert("end", line_out + "\n")
            self.log_text.see("end")
            self.log_text.configure(state="disabled")
            self._update_log_counter()

        try:
            if self.winfo_exists():
                self.after(0, _write)
        except tk.TclError:
            pass

    def copy_log(self) -> None:
        if not hasattr(self, "log_text") or not self.log_text.winfo_exists():
            return
        content = self.log_text.get("1.0", "end-1c")
        self.clipboard_clear()
        self.clipboard_append(content)
        self.update()
        self._append_log("[INFO] Весь лог скопирован в буфер обмена.")

    def clear_log(self) -> None:
        self._log_entries.clear()
        if hasattr(self, "log_text") and self.log_text.winfo_exists():
            self.log_text.configure(state="normal")
            self.log_text.delete("1.0", "end")
            self.log_text.configure(state="disabled")
        self._update_log_counter()

    # ------------------------- Поиск Ctrl+F -------------------------
    def _attach_find_bar(self, parent_frame: tk.Misc, target_text: tk.Text,
                         label_prefix: str = "Поиск", before_widget: Optional[tk.Misc] = None) -> None:
        find_bar = ctk.CTkFrame(parent_frame, fg_color=COLORS["surface_alt"], corner_radius=self._s(10))
        search_var = tk.StringVar()
        match_info_var = tk.StringVar(value="")
        target_text.tag_configure("search_match", background="#2F4E86", foreground="#FFFFFF")
        target_text.tag_configure("search_current", background=COLORS["accent"], foreground="#FFFFFF")
        match_positions: list[tuple[str, str]] = []
        current_idx = [-1]
        inner = ctk.CTkFrame(find_bar, fg_color="transparent")
        inner.pack(fill="x", padx=self._s(10), pady=self._s(6))
        ctk.CTkLabel(inner, text=f"🔍 {label_prefix}:", text_color=COLORS["text_muted"],
                     font=self._font(9)).pack(side="left", padx=(0, self._s(8)))
        search_entry = ctk.CTkEntry(
            inner, textvariable=search_var, width=self._s(200), height=self._s(30),
            fg_color=COLORS["input_bg"], border_color=COLORS["border"], border_width=1,
            corner_radius=self._s(8), text_color=COLORS["text"], font=self._font(9), bg_color="transparent",
        )
        search_entry.pack(side="left", padx=(0, self._s(8)))
        ctk.CTkLabel(inner, textvariable=match_info_var, text_color=COLORS["text_muted"],
                     font=self._font(9), width=self._s(86), anchor="w").pack(side="left", padx=(0, self._s(4)))

        def _highlight_current(idx: int) -> None:
            target_text.tag_remove("search_current", "1.0", "end")
            if not match_positions:
                match_info_var.set("0 совп.")
                return
            idx %= len(match_positions)
            current_idx[0] = idx
            start_pos, end_pos = match_positions[idx]
            target_text.tag_add("search_current", start_pos, end_pos)
            target_text.see(start_pos)
            match_info_var.set(f"{idx + 1} из {len(match_positions)}")

        def _perform_search(*_args) -> None:
            query = search_var.get()
            target_text.tag_remove("search_match", "1.0", "end")
            target_text.tag_remove("search_current", "1.0", "end")
            match_positions.clear()
            current_idx[0] = -1
            if not query:
                match_info_var.set("")
                return
            pos = "1.0"
            while True:
                idx = target_text.search(query, pos, stopindex="end", nocase=True)
                if not idx:
                    break
                end_pos = f"{idx}+{len(query)}c"
                match_positions.append((idx, end_pos))
                target_text.tag_add("search_match", idx, end_pos)
                pos = end_pos
            _highlight_current(0) if match_positions else match_info_var.set("Не найдено")

        def _next_match(_e=None) -> str:
            _perform_search() if not match_positions else _highlight_current(current_idx[0] + 1)
            return "break"

        def _prev_match(_e=None) -> str:
            _perform_search() if not match_positions else _highlight_current(current_idx[0] - 1)
            return "break"

        def _close_bar(_e=None) -> str:
            target_text.tag_remove("search_match", "1.0", "end")
            target_text.tag_remove("search_current", "1.0", "end")
            find_bar.pack_forget()
            target_text.focus_set()
            return "break"

        def _open_bar(_e=None) -> str:
            if not find_bar.winfo_ismapped():
                kw = {"side": "top", "fill": "x", "pady": (0, self._s(8))}
                if before_widget is not None:
                    kw["before"] = before_widget
                find_bar.pack(**kw)
            try:
                sel = target_text.get("sel.first", "sel.last").strip()
                if sel and "\n" not in sel and len(sel) <= 80:
                    search_var.set(sel)
            except tk.TclError:
                pass
            search_entry.focus_set()
            search_entry.select_range(0, "end")
            _perform_search()
            return "break"

        small = dict(bg_color=COLORS["secondary"], hover_color=COLORS["secondary_hover"],
                     pressed_color=COLORS["secondary_pressed"], border_color=COLORS["border"],
                     radius=self._s(7), padx=self._s(9), pady=self._s(3),
                     font=("Segoe UI", self._f(8), "bold"), parent_bg=COLORS["surface_alt"])
        RoundedButton(inner, text="▲", command=_prev_match, **small).pack(side="left", padx=(0, self._s(4)))
        RoundedButton(inner, text="▼", command=_next_match, **small).pack(side="left", padx=(0, self._s(6)))
        RoundedButton(inner, text="✕", command=_close_bar, bg_color=COLORS["secondary"],
                      hover_color=COLORS["danger_hover"], pressed_color=COLORS["danger_pressed"],
                      border_color=COLORS["border"], radius=self._s(7), padx=self._s(9), pady=self._s(3),
                      font=("Segoe UI", self._f(8), "bold"),
                      parent_bg=COLORS["surface_alt"]).pack(side="right")
        search_var.trace_add("write", _perform_search)
        search_entry.bind("<Return>", _next_match)
        search_entry.bind("<Shift-Return>", _prev_match)
        search_entry.bind("<Escape>", _close_bar)
        target_text.bind("<Control-f>", _open_bar)
        target_text.bind("<Control-F>", _open_bar)

    # ------------------------- Статус-индикаторы -------------------------
    def _start_zapret_transition_anim(self, starting: bool) -> None:
        if hasattr(self, "pulse_viz") and self.pulse_viz.winfo_exists():
            self.pulse_viz.trigger_pulse_spike(0.42 if starting else 0.65)

    def _start_status_pulse(self) -> None:
        if self._pulse_job is not None:
            try:
                self.after_cancel(self._pulse_job)
            except Exception:
                pass
            self._pulse_job = None

        def _tick() -> None:
            self._pulse_job = None
            if (not self.winfo_exists() or not hasattr(self, "status_pill")
                    or not self.status_pill.winfo_exists()):
                return
            prof = get_anim_profile()
            if not self._is_pulse_suppressed() and self._can_animate() and prof["key"] != "static":
                step = (0.09 if prof["key"] == "turbo" else 0.06) * self._anim_speed_multiplier()
                self._pulse_phase = (self._pulse_phase + step) % 1.0
                self._draw_status_pill()
                self._draw_tg_status_pill()
            delay = (max(22, int(round(42 / max(0.35, self._anim_speed_multiplier()))))
                     if prof["key"] != "static" else 160)
            self._pulse_job = self.after(delay, _tick)

        self._pulse_job = self.after(42, _tick)

    def _render_status_pill_widget(self, canvas: tk.Canvas, running: bool,
                                   label_text: str, min_w: int) -> None:
        pill_font = ("Segoe UI", self._f(9), "bold")
        measure = tkfont.Font(family="Segoe UI", size=self._f(9), weight="bold")
        dot_r, dot_cx = self._s(4), self._s(16)
        text_x = dot_cx + dot_r + self._s(8)
        desired_w = max(self._s(min_w), text_x + measure.measure(label_text) + self._s(16))
        desired_h = self._s(36)
        if abs(canvas.winfo_reqwidth() - desired_w) > 1:
            canvas.configure(width=desired_w, height=desired_h)
        w, h = max(desired_w, canvas.winfo_width()), max(desired_h, canvas.winfo_height())
        dot_color = COLORS["success"] if running else COLORS["danger"]
        prof = get_anim_profile()
        st_style = str(prof["status_style"])
        phase = self._pulse_phase
        pulse_active = (running and not self._is_pulse_suppressed()
                        and self._can_animate() and prof["key"] != "static")
        pulse = _ease_in_out_sine(abs((phase * 2.0) - 1.0)) if pulse_active else 0.0
        pill_rad = self._s(8) if prof["key"] == "cyber" else (h / 2)
        outline_col = (_lerp_color(COLORS["border"], dot_color, 0.35 + 0.45 * pulse)
                       if (running and prof["border_glow"])
                       else (_lerp_color(COLORS["border"], dot_color, 0.35) if running else COLORS["border"]))
        draw_rounded_rect(canvas, 1, 1, w - 1, h - 1, radius=pill_rad, fill=COLORS["surface"],
                          outline=outline_col, width=1.4 if (running and prof["border_glow"]) else 1.0)
        for i in range(10):
            yy = 2 + i
            alpha = 0.075 * (1.0 - i / 10.0)
            canvas.create_line(pill_rad, yy, w - pill_rad, yy,
                               fill=_lerp_color(COLORS["surface"], "#FFFFFF", alpha), width=1)
        canvas.create_line(pill_rad, 2, w - pill_rad, 2,
                           fill=_lerp_color(outline_col, "#FFFFFF", 0.30), width=1)
        if st_style == "radar_ping" and pulse_active:
            ping_r = dot_r + phase * self._s(8)
            canvas.create_oval(dot_cx - ping_r, h / 2 - ping_r, dot_cx + ping_r, h / 2 + ping_r,
                               outline=_lerp_color(dot_color, COLORS["surface"], phase), width=1.4)
        elif st_style == "double_ring_neon" and pulse_active:
            r1 = dot_r + self._s(2) + pulse * self._s(3)
            r2 = dot_r + self._s(5) + (1.0 - pulse) * self._s(3)
            canvas.create_oval(dot_cx - r2, h / 2 - r2, dot_cx + r2, h / 2 + r2,
                               outline=_lerp_color(COLORS["surface"], dot_color, 0.45), width=1.1)
            canvas.create_oval(dot_cx - r1, h / 2 - r1, dot_cx + r1, h / 2 + r1,
                               fill=_lerp_color(COLORS["surface"], dot_color, 0.28), outline="")
        elif st_style == "bouncy_orb" and pulse_active:
            dy = -abs(math.sin(phase * math.pi)) * self._s(3.5)
            halo = dot_r + self._s(2.5)
            canvas.create_oval(dot_cx - halo, h / 2 + dy - halo, dot_cx + halo, h / 2 + dy + halo,
                               fill=_lerp_color(COLORS["surface"], dot_color, 0.28), outline="")
            canvas.create_oval(dot_cx - dot_r, h / 2 + dy - dot_r, dot_cx + dot_r, h / 2 + dy + dot_r,
                               fill=dot_color, outline="")
            canvas.create_text(text_x, h / 2, text=label_text, anchor="w",
                               fill=COLORS["text"], font=pill_font)
            return
        elif st_style == "strobe_core" and pulse_active:
            halo = dot_r + self._s(1.5) + (self._s(5) if phase < 0.5 else 0)
            canvas.create_oval(dot_cx - halo, h / 2 - halo, dot_cx + halo, h / 2 + halo,
                               fill=_lerp_color(COLORS["surface"], "#FFFFFF", 0.35 if phase < 0.5 else 0.1),
                               outline="")
        elif st_style != "static_dot":
            halo = dot_r + self._s(2) + pulse * self._s(3.5)
            canvas.create_oval(dot_cx - halo, h / 2 - halo, dot_cx + halo, h / 2 + halo,
                               fill=_lerp_color(COLORS["surface"], dot_color, 0.22 + 0.25 * pulse), outline="")
        canvas.create_oval(dot_cx - dot_r, h / 2 - dot_r, dot_cx + dot_r, h / 2 + dot_r,
                           fill=dot_color, outline="")
        canvas.create_text(text_x, h / 2, text=label_text, anchor="w", fill=COLORS["text"], font=pill_font)

    def _draw_tg_status_pill(self) -> None:
        if not hasattr(self, "tg_status_pill") or not self.tg_status_pill.winfo_exists():
            return
        self.tg_status_pill.delete("all")
        running = self._is_tg_proxy_running()
        if running:
            if not self._tg_proxy_start_ts:
                self._tg_proxy_start_ts = time.monotonic()
            label = f"TG WS: ВКЛ · {self._format_uptime(self._tg_proxy_start_ts)}"
        else:
            self._tg_proxy_start_ts = None
            label = "TG WS: ВЫКЛ"
        self._render_status_pill_widget(self.tg_status_pill, running, label, min_w=140)

    def _draw_status_pill(self) -> None:
        if not hasattr(self, "status_pill") or not self.status_pill.winfo_exists():
            return
        self.status_pill.delete("all")
        running = self._is_winws2_running()
        if running:
            if not self._winws2_start_ts:
                self._winws2_start_ts = time.monotonic()
            label = f"winws2: ВКЛ · {self._format_uptime(self._winws2_start_ts)}"
        else:
            self._winws2_start_ts = None
            label = "winws2: ВЫКЛ"
        self._render_status_pill_widget(self.status_pill, running, label, min_w=154)

    def _refresh_status_ui(self, running: bool) -> None:
        was_running = self._is_winws2_running()
        self.status_var.set("Запущен" if running else "Остановлен")
        if running:
            if not self._winws2_start_ts:
                self._winws2_start_ts = time.monotonic()
        else:
            self._winws2_start_ts = None
        self._draw_status_pill()
        self._draw_tg_status_pill()
        if was_running != running:
            self._start_zapret_transition_anim(starting=running)
        if running:
            self._start_status_pulse()
        if hasattr(self, "pulse_viz") and self.pulse_viz.winfo_exists():
            self.pulse_viz._render()
        if hasattr(self, "start_btn") and self.start_btn.winfo_exists():
            self.start_btn.set_enabled(not running)
        if hasattr(self, "stop_btn") and self.stop_btn.winfo_exists():
            self.stop_btn.set_enabled(running)

    # ------------------------- Карточка путей -------------------------
    def _build_paths_and_launch_card(self, parent_container: tk.Misc,
                                     parent_bg: str = COLORS["surface"],
                                     card_bg: str = COLORS["surface"]) -> RoundedCard:
        btn_rad = self._s(10)
        entry_font = ("Segoe UI", self._f(10))
        btn_font = ("Segoe UI", self._f(9))
        sc = RoundedCard(parent_container, bg_color=card_bg, border_color=COLORS["border"],
                         parent_bg=parent_bg, radius=self._s(14), padx=self._s(14), pady=self._s(14))
        grid = sc.inner
        grid.columnconfigure(1, weight=1)

        def _row_label(r: int, text: str, nw: bool = False) -> None:
            ctk.CTkLabel(grid, text=text, text_color=COLORS["text_muted"], font=self._font(9),
                         anchor="nw" if nw else "w").grid(row=r, column=0, sticky="nw" if nw else "w",
                                                          padx=(0, self._s(10)), pady=(0, self._s(10)))

        secondary = dict(bg_color=COLORS["secondary"], hover_color=COLORS["secondary_hover"],
                         pressed_color=COLORS["secondary_pressed"], border_color=COLORS["border"],
                         radius=btn_rad, pady=self._s(7), font=btn_font, parent_bg=card_bg)
        primary = dict(bg_color=COLORS["accent"], hover_color=COLORS["accent_hover"],
                       pressed_color=COLORS["accent_pressed"], radius=btn_rad, pady=self._s(7),
                       font=btn_font, parent_bg=card_bg)

        _row_label(0, "Папка пресетов")
        RoundedEntry(grid, textvariable=self.preset_dir_var, parent_bg=card_bg, radius=btn_rad,
                     height=self._s(36), font=entry_font).grid(row=0, column=1, sticky="ew",
                                                               padx=(0, self._s(8)), pady=(0, self._s(10)))
        row0 = ctk.CTkFrame(grid, fg_color="transparent")
        row0.grid(row=0, column=2, pady=(0, self._s(10)))
        RoundedButton(row0, text="Папка", command=self._browse_preset_dir, padx=self._s(10),
                      **secondary).pack(side="left", padx=(0, self._s(5)))
        RoundedButton(row0, text="⚙ Пресеты", command=lambda: self._open_item_picker_modal("presets"),
                      padx=self._s(10), **primary).pack(side="left", padx=(0, self._s(5)))
        RoundedButton(row0, text="Открыть", command=self._open_current_preset_file, padx=self._s(10),
                      **secondary).pack(side="left")

        _row_label(1, "Файл winws2.exe")
        RoundedEntry(grid, textvariable=self.exe_var, parent_bg=card_bg, radius=btn_rad,
                     height=self._s(36), font=entry_font).grid(row=1, column=1, sticky="ew",
                                                               padx=(0, self._s(8)), pady=(0, self._s(10)))
        RoundedButton(grid, text="Обзор...", command=self._browse_exe, padx=self._s(14),
                      **secondary).grid(row=1, column=2, pady=(0, self._s(10)))

        _row_label(2, "Папка с Lua")
        RoundedEntry(grid, textvariable=self.lua_dir_var, parent_bg=card_bg, radius=btn_rad,
                     height=self._s(36), font=entry_font).grid(row=2, column=1, sticky="ew",
                                                               padx=(0, self._s(8)), pady=(0, self._s(10)))
        RoundedButton(grid, text="Выбрать папку", command=self._browse_lua_dir, padx=self._s(12),
                      **secondary).grid(row=2, column=2, pady=(0, self._s(10)))

        _row_label(3, "Списки доменов")
        RoundedEntry(grid, textvariable=self.list_var, parent_bg=card_bg, radius=btn_rad,
                     height=self._s(36), font=entry_font).grid(row=3, column=1, sticky="ew",
                                                               padx=(0, self._s(8)), pady=(0, self._s(10)))
        row3 = ctk.CTkFrame(grid, fg_color="transparent")
        row3.grid(row=3, column=2, pady=(0, self._s(10)))
        RoundedButton(row3, text="📁 Найти", command=self._find_and_pick_lists_folder, padx=self._s(10),
                      **secondary).pack(side="left", padx=(0, self._s(5)))
        RoundedButton(row3, text="⚙ Листы", command=lambda: self._open_item_picker_modal("lists"),
                      padx=self._s(10), **primary).pack(side="left", padx=(0, self._s(5)))
        RoundedButton(row3, text="Открыть", command=self._open_current_list_file, padx=self._s(10),
                      **secondary).pack(side="left")

        _row_label(4, "Аргументы запуска", nw=True)
        args_cell = ctk.CTkFrame(grid, fg_color="transparent")
        args_cell.grid(row=4, column=1, columnspan=2, sticky="ew")
        args_frame = ctk.CTkFrame(args_cell, fg_color=COLORS["input_bg"], corner_radius=self._s(10),
                                  border_width=1, border_color=COLORS["border"])
        args_frame.pack(fill="x")
        self.args_text = tk.Text(
            args_frame, height=4, bg=COLORS["input_bg"], fg=COLORS["text"],
            insertbackground=COLORS["text"], selectbackground=COLORS["accent"],
            selectforeground="#FFFFFF", relief="flat", bd=0, highlightthickness=0,
            padx=self._s(12), pady=self._s(9), font=("Consolas", self._f(10)), wrap="word", undo=True,
        )
        args_scroll = ctk.CTkScrollbar(args_frame, orientation="vertical", command=self.args_text.yview,
                                       button_color=COLORS["surface_alt"],
                                       button_hover_color=COLORS["border_focus"],
                                       fg_color="transparent", width=self._s(12))
        self.args_text.configure(yscrollcommand=lambda a, b: args_scroll.set(float(a), float(b)))
        self.args_text.pack(side="left", fill="both", expand=True, padx=(self._s(4), 0), pady=self._s(4))
        args_scroll.pack(side="right", fill="y", padx=(0, self._s(4)), pady=self._s(6))
        self._attach_find_bar(args_cell, self.args_text, "Поиск в аргументах", before_widget=args_frame)
        if self.args_var.get():
            self.args_text.insert("1.0", self.args_var.get())

        def _sync_args_var(_e=None) -> None:
            if not self.args_text.winfo_exists():
                return
            current = self.args_text.get("1.0", "end-1c")
            if self.args_var.get() != current:
                self.args_var.set(current)

        def _on_args_var_changed(*_a) -> None:
            if not hasattr(self, "args_text") or not self.args_text.winfo_exists():
                return
            if self.args_text.get("1.0", "end-1c") != self.args_var.get():
                self.args_text.delete("1.0", "end")
                self.args_text.insert("1.0", self.args_var.get())

        self.args_text.bind("<KeyRelease>", _sync_args_var)
        self.args_text.bind("<<Paste>>", lambda _e: self.after_idle(_sync_args_var))
        self.args_text.bind("<FocusOut>", _sync_args_var)
        self.args_var.trace_add("write", _on_args_var_changed)
        return sc

    # ------------------------- Главный экран -------------------------
    def _build_ui(self) -> None:
        if self._shell is not None and self._shell.winfo_exists():
            self._shell.destroy()
        self._drawer_open = False
        self._drawer_area = None
        self._nav_search_entry = None
        self.configure(fg_color=COLORS["bg"])
        card_radius = self._s(14)
        btn_rad = self._s(10)

        shell = ctk.CTkFrame(self, fg_color="transparent")
        shell.pack(fill="both", expand=True, padx=self._s(22), pady=self._s(18))
        self._shell = shell

        header = ctk.CTkFrame(shell, fg_color="transparent")
        header.pack(fill="x", pady=(0, self._s(14)))
        self.menu_btn = ctk.CTkButton(
            header, text="☰", width=self._s(44), height=self._s(44), corner_radius=self._s(12),
            fg_color=COLORS["surface"], hover_color=COLORS["surface_alt"], border_width=1,
            border_color=COLORS["border"], text_color=COLORS["text"], font=self._font(16),
            command=self.toggle_custom_drawer, bg_color="transparent",
        )
        self.menu_btn.pack(side="left", anchor="n", padx=(0, self._s(14)), pady=(self._s(2), 0))
        left_header = ctk.CTkFrame(header, fg_color="transparent")
        left_header.pack(side="left", fill="x", expand=True)
        ctk.CTkLabel(left_header, text="bypass tool v2.2.85", text_color=COLORS["text"],
                     font=self._font(18, "bold")).pack(anchor="w")
        ctk.CTkLabel(left_header, text=f"Папка лаунчера: {self.base_dir}",
                     text_color=COLORS["text_muted"], font=self._font(9)).pack(anchor="w", pady=(self._s(3), 0))
        right_header = ctk.CTkFrame(header, fg_color="transparent")
        right_header.pack(side="right", anchor="center")
        self.tg_status_pill = tk.Canvas(right_header, width=self._s(164), height=self._s(36),
                                        bg=COLORS["bg"], highlightthickness=0, bd=0)
        self.tg_status_pill.pack(side="left", padx=(0, self._s(10)))
        self.tg_status_pill.bind("<Configure>", lambda _e: self._draw_tg_status_pill())
        self.status_pill = tk.Canvas(right_header, width=self._s(154), height=self._s(36),
                                     bg=COLORS["bg"], highlightthickness=0, bd=0)
        self.status_pill.pack(side="left")
        self.status_pill.bind("<Configure>", lambda _e: self._draw_status_pill())

        body = ctk.CTkFrame(shell, fg_color="transparent")
        body.pack(fill="both", expand=True)
        dashboard = ctk.CTkFrame(body, fg_color="transparent")
        dashboard.pack(fill="both", expand=True)
        self._dashboard = dashboard
        self._drawer = ctk.CTkFrame(body, fg_color="transparent")

        self.pulse_viz = NetworkPulseVisualizer(dashboard, self, height=self._s(196))
        self.pulse_viz.pack(fill="x", pady=(0, self._s(14)))

        actions = ctk.CTkFrame(dashboard, fg_color="transparent")
        actions.pack(fill="x", pady=(0, self._s(14)))
        bold = ("Segoe UI", self._f(10), "bold")
        reg = ("Segoe UI", self._f(9))
        self.start_btn = RoundedButton(actions, text="▶  Запустить", command=self.start_process,
                                       bg_color=COLORS["accent"], hover_color=COLORS["accent_hover"],
                                       pressed_color=COLORS["accent_pressed"], radius=btn_rad,
                                       padx=self._s(18), pady=self._s(10), font=bold, parent_bg=COLORS["bg"])
        self.start_btn.pack(side="left", padx=(0, self._s(8)))
        self.stop_btn = RoundedButton(actions, text="■  Остановить", command=self.stop_process,
                                      bg_color=COLORS["danger"], hover_color=COLORS["danger_hover"],
                                      pressed_color=COLORS["danger_pressed"], radius=btn_rad,
                                      padx=self._s(16), pady=self._s(10), font=bold, parent_bg=COLORS["bg"])
        self.stop_btn.pack(side="left", padx=(0, self._s(8)))
        sec = dict(bg_color=COLORS["secondary"], hover_color=COLORS["secondary_hover"],
                   pressed_color=COLORS["secondary_pressed"], border_color=COLORS["border"],
                   radius=btn_rad, pady=self._s(10), font=reg, parent_bg=COLORS["bg"])
        RoundedButton(actions, text="⚙ Пути и пресеты",
                      command=lambda: self.open_settings_section("paths_launch"),
                      padx=self._s(13), **sec).pack(side="left", padx=(0, self._s(8)))
        RoundedButton(actions, text="↻ Рестарт", command=lambda: self._restart_winws2_process(self),
                      padx=self._s(12), **sec).pack(side="left", padx=(0, self._s(8)))
        RoundedButton(actions, text="Открыть папку", command=self._open_base_dir,
                      padx=self._s(12), **sec).pack(side="left")
        RoundedButton(actions, text="Очистить лог", command=self.clear_log,
                      padx=self._s(12), **sec).pack(side="right")
        RoundedButton(actions, text="📋 Копировать лог", command=self.copy_log,
                      padx=self._s(12), **sec).pack(side="right", padx=(0, self._s(8)))

        log_card = ctk.CTkFrame(dashboard, fg_color=COLORS["surface"], corner_radius=card_radius,
                                border_width=1, border_color=COLORS["border"], bg_color="transparent")
        log_card.pack(fill="both", expand=True)
        log_header = ctk.CTkFrame(log_card, fg_color="transparent")
        log_header.pack(fill="x", padx=self._s(16), pady=(self._s(12), self._s(8)))
        log_left = ctk.CTkFrame(log_header, fg_color="transparent")
        log_left.pack(side="left")
        ctk.CTkLabel(log_left, text="ЖУРНАЛ", text_color=COLORS["text_muted"],
                     font=self._font(9, "bold")).pack(side="left")
        ctk.CTkLabel(log_left, textvariable=self.log_count_var, fg_color=COLORS["surface_alt"],
                     corner_radius=self._s(8), text_color=COLORS["text_muted"],
                     font=self._font(8, "bold"), width=self._s(76),
                     height=self._s(22)).pack(side="left", padx=(self._s(10), self._s(12)))
        self._log_filter_seg = ctk.CTkSegmentedButton(
            log_left, values=["Все", "Ошибки / WARN", "TG / Сеть"],
            command=lambda label: self._set_log_level_filter(
                {"Все": "all", "Ошибки / WARN": "warn_err", "TG / Сеть": "tg_net"}[label]),
            font=self._font(8, "bold"), height=self._s(28), corner_radius=self._s(8), border_width=0,
            fg_color=COLORS["secondary"], selected_color=COLORS["accent"],
            selected_hover_color=COLORS["accent_hover"], unselected_color=COLORS["secondary"],
            unselected_hover_color=COLORS["secondary_hover"], text_color=COLORS["text"],
            bg_color="transparent",
        )
        self._log_filter_seg.set({"all": "Все", "warn_err": "Ошибки / WARN",
                                  "tg_net": "TG / Сеть"}[self.log_level_filter_var.get()])
        self._log_filter_seg.pack(side="left")
        quick = ctk.CTkFrame(log_header, fg_color="transparent")
        quick.pack(side="right")
        qbtn = dict(bg_color=COLORS["secondary"], hover_color=COLORS["secondary_hover"],
                    pressed_color=COLORS["secondary_pressed"], border_color=COLORS["border"],
                    radius=self._s(8), padx=self._s(11), pady=self._s(5),
                    font=("Segoe UI", self._f(8), "bold"), parent_bg=COLORS["surface"])
        RoundedButton(quick, text="🌐 Сеть", command=lambda: self._check_endpoints_reachability(self),
                      **qbtn).pack(side="left", padx=(0, self._s(6)))
        RoundedButton(quick, text="🧹 DNS", command=lambda: self._flush_dns_cache(self),
                      **qbtn).pack(side="left")

        text_container = ctk.CTkFrame(log_card, fg_color=COLORS["input_bg"], corner_radius=self._s(10),
                                      border_width=1, border_color=COLORS["border"])
        text_container.pack(fill="both", expand=True, padx=self._s(16), pady=(0, self._s(16)))
        self.log_text = tk.Text(
            text_container, bg=COLORS["input_bg"], fg=COLORS["text"], insertbackground=COLORS["text"],
            selectbackground=COLORS["accent"], relief="flat", bd=0, highlightthickness=0,
            padx=self._s(10), pady=self._s(8), font=("Consolas", self._f(10)), wrap="none", state="disabled",
        )
        y_scroll = ctk.CTkScrollbar(text_container, orientation="vertical", command=self.log_text.yview,
                                    button_color=COLORS["surface_alt"],
                                    button_hover_color=COLORS["border_focus"],
                                    fg_color="transparent", width=self._s(12))
        x_scroll = ctk.CTkScrollbar(text_container, orientation="horizontal", command=self.log_text.xview,
                                    button_color=COLORS["surface_alt"],
                                    button_hover_color=COLORS["border_focus"],
                                    fg_color="transparent", height=self._s(12))
        self.log_text.configure(yscrollcommand=lambda a, b: y_scroll.set(float(a), float(b)),
                                xscrollcommand=lambda a, b: x_scroll.set(float(a), float(b)))
        self.log_text.grid(row=0, column=0, sticky="nsew", padx=(self._s(4), 0), pady=(self._s(4), 0))
        y_scroll.grid(row=0, column=1, sticky="ns", padx=(0, self._s(4)), pady=self._s(6))
        x_scroll.grid(row=1, column=0, sticky="ew", padx=self._s(6), pady=(0, self._s(4)))
        text_container.rowconfigure(0, weight=1)
        text_container.columnconfigure(0, weight=1)
        self._attach_find_bar(log_card, self.log_text, "Поиск в логе", before_widget=text_container)
        self._draw_hamburger_btn()

    # ------------------------- Меню настроек -------------------------
    def _draw_hamburger_btn(self) -> None:
        if not hasattr(self, "menu_btn") or not self.menu_btn.winfo_exists():
            return
        is_open = bool(self._drawer_open)
        self.menu_btn.configure(
            text="✕" if is_open else "☰",
            fg_color=COLORS["surface_alt"] if is_open else COLORS["surface"],
            border_color=COLORS["border_focus"] if is_open else COLORS["border"],
            text_color=COLORS["accent_hover"] if is_open else COLORS["text"],
        )

    def _on_escape(self, _event: Optional[tk.Event] = None):
        if self._drawer_open:
            self._close_inline_drawer()
            return "break"
        return None

    def _on_ctrl_k(self, _event: Optional[tk.Event] = None):
        if self._drawer_open and self._nav_search_entry is not None and self._nav_search_entry.winfo_exists():
            self._nav_search_entry.focus_set()
            return "break"
        return None

    def toggle_custom_drawer(self) -> None:
        try:
            if self._drawer_open:
                self._close_inline_drawer()
            else:
                self._open_inline_drawer(animate=True)
        except Exception as exc:
            self._drawer_open = False
            self._draw_hamburger_btn()
            if self._drawer is not None and self._drawer.winfo_exists():
                self._drawer.pack_forget()
            if self._dashboard is not None and self._dashboard.winfo_exists():
                self._dashboard.pack(fill="both", expand=True)
            self._append_log(f"[ERROR] Меню настроек: {exc}")
            messagebox.showerror("Меню настроек", f"Не удалось открыть меню настроек:\n{exc}")

    def open_custom_drawer(self) -> None:
        if not self._drawer_open:
            self.toggle_custom_drawer()

    def open_settings_section(self, section_key: str) -> None:
        self._drawer_active_tab = section_key
        if self._drawer_open and hasattr(self, "_drawer_show_section_fn"):
            self._drawer_show_section_fn(section_key)
        else:
            self.toggle_custom_drawer()

    def _close_inline_drawer(self) -> None:
        if self._drawer_anim_job is not None:
            try:
                self.after_cancel(self._drawer_anim_job)
            except Exception:
                pass
            self._drawer_anim_job = None
        self._drawer_open = False
        self._draw_hamburger_btn()
        if self._drawer is not None and self._drawer.winfo_exists():
            self._drawer.pack_forget()
        if self._dashboard is not None and self._dashboard.winfo_exists():
            self._dashboard.pack(fill="both", expand=True)
        self._drawer_area = None
        self._nav_search_entry = None
        if hasattr(self, "pulse_viz") and self.pulse_viz.winfo_exists():
            self.pulse_viz._render()

    def _open_inline_drawer(self, animate: bool = True) -> None:
        if self._drawer_anim_job is not None:
            try:
                self.after_cancel(self._drawer_anim_job)
            except Exception:
                pass
            self._drawer_anim_job = None
        if self._drawer is None or not self._drawer.winfo_exists():
            raise RuntimeError("Контейнер меню не создан.")
        for ch in list(self._drawer.winfo_children()):
            ch.destroy()
        self._drawer_open = True
        self._draw_hamburger_btn()
        if self._dashboard is not None and self._dashboard.winfo_exists():
            self._dashboard.pack_forget()
        self._drawer.pack(fill="both", expand=True)
        btn_rad = self._s(10)
        card_rad = self._s(14)

        nav = ctk.CTkFrame(self._drawer, fg_color=COLORS["surface"], corner_radius=self._s(14),
                           width=self._s(238))
        nav.pack(side="left", fill="y", padx=(0, self._s(14)))
        nav.pack_propagate(False)
        RoundedButton(
            nav, text="←  Главная", command=self._close_inline_drawer,
            bg_color=COLORS["secondary"], hover_color=COLORS["secondary_hover"],
            pressed_color=COLORS["secondary_pressed"], border_color=COLORS["border"],
            radius=btn_rad, padx=self._s(12), pady=self._s(9),
            font=("Segoe UI", self._f(9), "bold"), parent_bg=COLORS["surface"],
        ).pack(fill="x", padx=self._s(10), pady=(self._s(10), self._s(8)))
        nav_filter_var = tk.StringVar()
        self._nav_search_entry = ctk.CTkEntry(
            nav, textvariable=nav_filter_var, height=self._s(34), fg_color=COLORS["input_bg"],
            border_color=COLORS["border"], border_width=1, corner_radius=self._s(9),
            text_color=COLORS["text"], font=self._font(9), placeholder_text="Поиск раздела (Ctrl+K)",
            placeholder_text_color=COLORS["text_muted"], bg_color="transparent",
        )
        self._nav_search_entry.pack(fill="x", padx=self._s(10), pady=(0, self._s(6)))

        right_host = tk.Frame(self._drawer, bg=COLORS["bg"])
        right_host.pack(side="left", fill="both", expand=True)
        area = ScrollArea(self, right_host, COLORS["bg"])
        area.host.pack(fill="both", expand=True)
        self._drawer_area = area
        content = area.inner

        specs: list[tuple[str, list[tuple[str, str, str]]]] = [
            ("Основные", [
                ("paths_launch", "⚙", "Пути и запуск"),
                ("quick_access", "⌨", "бысрый доступ"),
                ("log_saving", "💾", "сохранение логов"),
            ]),
            ("Оформление", [("colors", "🖌", "Цвета вручную"), ("animations", "✨", "Анимации и вид")]),
            ("Инструменты", [("tgws", "✈", "TG WS прокси"), ("utilities", "🛠", "Утилиты и сеть")]),
        ]
        nav_rows: dict[str, ctk.CTkButton] = {}
        pages: dict[str, ctk.CTkFrame] = {}

        def _paint(btn: ctk.CTkButton, active: bool) -> None:
            if btn.winfo_exists():
                btn.configure(
                    fg_color=_lerp_color(COLORS["surface_alt"], COLORS["accent"], 0.22) if active else "transparent",
                    text_color=COLORS["text"] if active else COLORS["text_muted"],
                    font=self._font(10, "bold" if active else "normal"),
                )

        def _apply_filter(*_a) -> None:
            q = nav_filter_var.get().strip().lower()
            for _cat, items in specs:
                for k, _ic, _ttl in items:
                    b = nav_rows.get(k)
                    if b is not None and b.winfo_exists():
                        b.pack_forget()
            for cat, items in specs:
                for k, _ic, ttl in items:
                    b = nav_rows.get(k)
                    if b is None or not b.winfo_exists():
                        continue
                    if (not q) or q in ttl.lower() or q in cat.lower() or q in k.lower():
                        b.pack(fill="x", padx=self._s(8), pady=(0, self._s(3)))

        nav_filter_var.trace_add("write", _apply_filter)

        def _show_section(key: str) -> None:
            if key not in pages:
                key = "paths_launch"
            self._drawer_active_tab = key
            for k, fr in pages.items():
                fr.pack(fill="x", expand=True) if k == key else fr.pack_forget()
            for k, b in nav_rows.items():
                _paint(b, k == key)
            area.reset()
            area.set_offset(0)
            self.after_idle(area.sync)

        self._drawer_show_section_fn = _show_section

        for cat, items in specs:
            ctk.CTkLabel(nav, text=cat.upper(), text_color=COLORS["text_muted"],
                         font=self._font(8, "bold"), anchor="w").pack(anchor="w", fill="x",
                                                                      padx=self._s(18),
                                                                      pady=(self._s(10), self._s(4)))
            for k, ic, ttl in items:
                b = ctk.CTkButton(
                    nav, text=f"{ic}   {ttl}", anchor="w", height=self._s(40),
                    corner_radius=self._s(10), fg_color="transparent",
                    hover_color=COLORS["surface_alt"], text_color=COLORS["text_muted"],
                    font=self._font(10), bg_color="transparent",
                    command=lambda key=k: _show_section(key),
                )
                b.pack(fill="x", padx=self._s(8), pady=(0, self._s(3)))
                nav_rows[k] = b
                pages[k] = ctk.CTkFrame(content, fg_color="transparent")

        def _head(page: ctk.CTkFrame, title: str, desc: str = "") -> None:
            ctk.CTkLabel(page, text=title, text_color=COLORS["text"], font=self._font(15, "bold"),
                         anchor="w", justify="left").pack(anchor="w", fill="x",
                                                          pady=(self._s(2), self._s(4)))
            if desc:
                ctk.CTkLabel(page, text=desc, text_color=COLORS["text_muted"], font=self._font(9),
                             anchor="w", justify="left",
                             wraplength=self._s(430)).pack(anchor="w", fill="x", pady=(0, self._s(12)))

        def _safe_build(page: ctk.CTkFrame, builder: Callable[[], None]) -> None:
            try:
                builder()
            except Exception as exc:
                ctk.CTkLabel(page, text=f"Раздел временно недоступен:\n{exc}",
                             text_color=COLORS["danger"], font=self._font(10), justify="left",
                             wraplength=self._s(420)).pack(anchor="w", pady=self._s(10))
                self._append_log(f"[ERROR] Раздел меню: {exc}")

        def _build_paths_page() -> None:
            page = pages["paths_launch"]
            _head(page, "Пути, пресеты и аргументы",
                  "Пресеты, winws2.exe, рабочая папка Lua, списки доменов и аргументы командной строки.")
            self._build_paths_and_launch_card(page, parent_bg=COLORS["bg"],
                                              card_bg=COLORS["surface"]).pack(fill="x", pady=(0, self._s(12)))
            foot = ctk.CTkFrame(page, fg_color="transparent")
            foot.pack(fill="x", pady=(0, self._s(14)))
            sec_btn = dict(bg_color=COLORS["secondary"], hover_color=COLORS["secondary_hover"],
                           pressed_color=COLORS["secondary_pressed"], border_color=COLORS["border"],
                           radius=btn_rad, padx=self._s(12), pady=self._s(9),
                           font=("Segoe UI", self._f(9)), parent_bg=COLORS["bg"])
            RoundedButton(foot, text="📋 Копировать команду",
                          command=lambda: self._copy_launch_command(self),
                          **sec_btn).pack(side="left", padx=(0, self._s(8)))
            RoundedButton(foot, text="🔍 Проверить EXE и Lua",
                          command=lambda: self._check_lua_and_exe_integrity(self),
                          **sec_btn).pack(side="left")

        def _build_colors_page() -> None:
            page = pages["colors"]
            _head(page, "Цвета вручную",
                  "Тонкая настройка палитры. Изменения сохраняются в winws2_settings.json.")
            cvars: dict[str, tk.StringVar] = {}
            swatches: dict[str, ctk.CTkFrame] = {}

            def _pick(key: str) -> None:
                picked = colorchooser.askcolor(color=cvars[key].get(),
                                               title=f"Цвет: {COLOR_LABELS.get(key, key)}", parent=self)
                if picked and picked[1]:
                    hex_val = picked[1].upper()
                    cvars[key].set(hex_val)
                    self.custom_colors[key] = hex_val
                    COLORS[key] = hex_val
                    self._save_settings()

            def _apply_manual() -> None:
                for k, v in cvars.items():
                    val = v.get().strip().upper()
                    if val.startswith("#") and len(val) in (4, 7):
                        self.custom_colors[k] = val
                self._apply_palette(self.custom_colors, rebuild=True)

            for key, title_ru in COLOR_LABELS.items():
                rc = RoundedCard(page, bg_color=COLORS["surface"], border_color=COLORS["border"],
                                 parent_bg=COLORS["bg"], radius=card_rad, padx=self._s(12),
                                 pady=self._s(8), interactive_hover=True)
                rc.pack(fill="x", pady=(0, self._s(8)))
                ctk.CTkLabel(rc.inner, text=title_ru, text_color=COLORS["text"], font=self._font(9),
                             width=self._s(168), anchor="w").pack(side="left")
                cvar = tk.StringVar(value=self.custom_colors.get(key, COLORS.get(key, "#000000")))
                cvars[key] = cvar
                sw = ctk.CTkFrame(rc.inner, width=self._s(24), height=self._s(22),
                                  corner_radius=self._s(6), fg_color=cvar.get(),
                                  border_width=1, border_color=COLORS["border"])
                sw.pack(side="left", padx=(0, self._s(8)))
                sw.pack_propagate(False)
                swatches[key] = sw

                def _on_var(*_a, k=key) -> None:
                    w = swatches.get(k)
                    if w is not None and w.winfo_exists():
                        val = cvars[k].get().strip()
                        if val.startswith("#") and len(val) in (4, 7):
                            w.configure(fg_color=val)

                cvar.trace_add("write", _on_var)
                RoundedEntry(rc.inner, textvariable=cvar, parent_bg=COLORS["surface"],
                             radius=self._s(8), height=self._s(30), font=("Consolas", self._f(9)),
                             width=self._s(96)).pack(side="left", padx=(0, self._s(8)))
                RoundedButton(rc.inner, text="Выбрать...", command=lambda k=key: _pick(k),
                              bg_color=COLORS["secondary"], hover_color=COLORS["secondary_hover"],
                              pressed_color=COLORS["secondary_pressed"], border_color=COLORS["border"],
                              radius=self._s(8), padx=self._s(10), pady=self._s(5),
                              font=("Segoe UI", self._f(8)),
                              parent_bg=COLORS["surface"]).pack(side="right")
            foot = ctk.CTkFrame(page, fg_color="transparent")
            foot.pack(fill="x", pady=(self._s(6), self._s(14)))
            RoundedButton(foot, text="Применить цвета", command=_apply_manual,
                          bg_color=COLORS["accent"], hover_color=COLORS["accent_hover"],
                          pressed_color=COLORS["accent_pressed"], radius=btn_rad,
                          padx=self._s(15), pady=self._s(9),
                          font=("Segoe UI", self._f(9), "bold"),
                          parent_bg=COLORS["bg"]).pack(side="left", padx=(0, self._s(8)))
            RoundedButton(foot, text="Сбросить цвета", command=self._reset_colors,
                          bg_color=COLORS["secondary"], hover_color=COLORS["secondary_hover"],
                          pressed_color=COLORS["secondary_pressed"], border_color=COLORS["border"],
                          radius=btn_rad, padx=self._s(13), pady=self._s(9),
                          font=("Segoe UI", self._f(9)), parent_bg=COLORS["bg"]).pack(side="left")

        def _build_tg_page() -> None:
            page = pages["tgws"]
            _head(page, "TG WS прокси",
                  "Локальный прокси для Telegram: режим, адрес, порт и секрет. "
                  "QR-код работает без внешних библиотек.")
            sw_card = RoundedCard(page, bg_color=COLORS["surface"], border_color=COLORS["border"],
                                  parent_bg=COLORS["bg"], radius=card_rad, padx=self._s(14), pady=self._s(12))
            sw_card.pack(fill="x", pady=(0, self._s(12)))
            switch = dict(progress_color=COLORS["accent"], fg_color=COLORS["surface_alt"],
                          button_color=COLORS["text"], button_hover_color=COLORS["accent_hover"],
                          text_color=COLORS["text"])
            ctk.CTkSwitch(sw_card.inner, text="Включить TgWsProxy_windows.exe",
                          variable=self.tg_proxy_enabled_var, command=self._save_settings,
                          font=self._font(9, "bold"), **switch).pack(anchor="w")
            ctk.CTkSwitch(sw_card.inner, text="Автозапуск при старте лаунчера",
                          variable=self.tg_proxy_autostart_var, command=self._save_settings,
                          font=self._font(9), **switch).pack(anchor="w", pady=(self._s(8), 0))

            f_card = RoundedCard(page, bg_color=COLORS["surface"], border_color=COLORS["border"],
                                 parent_bg=COLORS["bg"], radius=card_rad, padx=self._s(14), pady=self._s(14))
            f_card.pack(fill="x", pady=(0, self._s(12)))
            f_card.inner.columnconfigure(1, weight=1)

            def _field(r: int, lbl: str, var: tk.StringVar, custom: bool = False) -> None:
                ctk.CTkLabel(f_card.inner, text=lbl, text_color=COLORS["text_muted"],
                             font=self._font(9), anchor="w").grid(row=r, column=0, sticky="w",
                                                                  padx=(0, self._s(10)), pady=(0, self._s(8)))
                RoundedEntry(f_card.inner, textvariable=var, radius=self._s(8), height=self._s(32),
                             parent_bg=COLORS["surface"], font=("Consolas", self._f(9))).grid(
                    row=r, column=1, sticky="ew", pady=(0, self._s(8)),
                    padx=(0, self._s(8) if custom else 0))
                if custom:
                    RoundedButton(f_card.inner, text="Свой TG WS",
                                  command=lambda: self._choose_custom_tg_ws_proxy(self),
                                  bg_color=COLORS["accent"], hover_color=COLORS["accent_hover"],
                                  pressed_color=COLORS["accent_pressed"], radius=self._s(8),
                                  padx=self._s(10), pady=self._s(6),
                                  font=("Segoe UI", self._f(8), "bold"),
                                  parent_bg=COLORS["surface"]).grid(row=r, column=2, pady=(0, self._s(8)))

            _field(0, "Файл прокси", self.tg_proxy_exe_var, custom=True)
            _field(1, "Режим", self.tg_proxy_mode_var)
            _field(2, "Хост", self.tg_proxy_host_var)
            _field(3, "Порт", self.tg_proxy_port_var)
            _field(4, "Секрет", self.tg_proxy_secret_var)
            secret_btns = ctk.CTkFrame(f_card.inner, fg_color="transparent")
            secret_btns.grid(row=4, column=2, sticky="w", padx=(self._s(8), 0), pady=(0, self._s(8)))
            RoundedButton(
                secret_btns, text="🎲 dd",
                command=lambda: self._generate_tg_secret("dd"),
                bg_color=COLORS["accent"], hover_color=COLORS["accent_hover"],
                pressed_color=COLORS["accent_pressed"], radius=self._s(8),
                padx=self._s(9), pady=self._s(6), font=("Segoe UI", self._f(8), "bold"),
                parent_bg=COLORS["surface"],
            ).pack(side="left", padx=(0, self._s(4)))
            RoundedButton(
                secret_btns, text="🎲 ee",
                command=lambda: self._generate_tg_secret("ee"),
                bg_color=COLORS["accent_alt"],
                hover_color=_lerp_color(COLORS["accent_alt"], "#FFFFFF", 0.18),
                pressed_color=_lerp_color(COLORS["accent_alt"], "#000000", 0.18),
                radius=self._s(8), padx=self._s(9), pady=self._s(6),
                font=("Segoe UI", self._f(8), "bold"), parent_bg=COLORS["surface"],
            ).pack(side="left", padx=(0, self._s(4)))
            RoundedButton(
                secret_btns, text="hex",
                command=lambda: self._generate_tg_secret("hex"),
                bg_color=COLORS["secondary"], hover_color=COLORS["secondary_hover"],
                pressed_color=COLORS["secondary_pressed"], border_color=COLORS["border"],
                radius=self._s(8), padx=self._s(9), pady=self._s(6),
                font=("Segoe UI", self._f(8)), parent_bg=COLORS["surface"],
            ).pack(side="left")
            _field(5, "Доп. аргументы", self.tg_proxy_args_var)

            act = ctk.CTkFrame(page, fg_color="transparent")
            act.pack(fill="x", pady=(0, self._s(8)))
            RoundedButton(act, text="Запустить TG WS",
                          command=lambda: (self.start_tg_proxy(False), self._draw_tg_status_pill()),
                          bg_color=COLORS["accent"], hover_color=COLORS["accent_hover"],
                          pressed_color=COLORS["accent_pressed"], radius=btn_rad,
                          padx=self._s(13), pady=self._s(9),
                          font=("Segoe UI", self._f(9), "bold"),
                          parent_bg=COLORS["bg"]).pack(side="left", padx=(0, self._s(8)))
            RoundedButton(act, text="Запустить ТГ", command=lambda: self.launch_telegram(self),
                          bg_color=COLORS["success"],
                          hover_color=_lerp_color(COLORS["success"], "#FFFFFF", 0.18),
                          pressed_color=COLORS["success"], fg_color="#0B3D2A", radius=btn_rad,
                          padx=self._s(13), pady=self._s(9),
                          font=("Segoe UI", self._f(9), "bold"), parent_bg=COLORS["bg"]).pack(side="left")

            act2 = ctk.CTkFrame(page, fg_color="transparent")
            act2.pack(fill="x", pady=(0, self._s(8)))
            RoundedButton(act2, text="🔗 Скопировать ссылку прокси",
                          command=lambda: self._copy_tg_proxy_link(self),
                          bg_color=COLORS["secondary"], hover_color=COLORS["secondary_hover"],
                          pressed_color=COLORS["secondary_pressed"], border_color=COLORS["border"],
                          radius=btn_rad, padx=self._s(13), pady=self._s(9),
                          font=("Segoe UI", self._f(9)),
                          parent_bg=COLORS["bg"]).pack(side="left", padx=(0, self._s(8)))
            RoundedButton(act2, text="📱 QR-код прокси", command=lambda: self._show_tg_proxy_qr(self),
                          bg_color=COLORS["accent_alt"],
                          hover_color=_lerp_color(COLORS["accent_alt"], "#FFFFFF", 0.18),
                          pressed_color=_lerp_color(COLORS["accent_alt"], "#000000", 0.18),
                          radius=btn_rad, padx=self._s(13), pady=self._s(9),
                          font=("Segoe UI", self._f(9), "bold"), parent_bg=COLORS["bg"]).pack(side="left")
            ctk.CTkLabel(page, text=f"QR-генератор: {qr_engine_name()} — установка библиотек не требуется.",
                         text_color=COLORS["text_muted"], font=self._font(8), anchor="w",
                         justify="left", wraplength=self._s(430)).pack(anchor="w", fill="x",
                                                                       pady=(0, self._s(14)))

        def _build_animations_page() -> None:
            page = pages["animations"]
            _head(page, "Анимации и вид",
                  "Режим меняет визуализатор, индикаторы статуса и анимацию интерфейса.")
            tune = RoundedCard(page, bg_color=COLORS["surface"], border_color=COLORS["border_focus"],
                               parent_bg=COLORS["bg"], radius=card_rad, padx=self._s(14), pady=self._s(12))
            tune.pack(fill="x", pady=(0, self._s(10)))
            row = ctk.CTkFrame(tune.inner, fg_color="transparent")
            row.pack(fill="x", pady=(0, self._s(10)))
            ctk.CTkLabel(row, text="Скорость:", text_color=COLORS["text_muted"],
                         font=self._font(9)).pack(side="left", padx=(0, self._s(10)))

            def _speed(value: str) -> None:
                self.animation_speed_var.set(value)
                self._sync_global_anim_state()
                self._save_settings()
                self._draw_status_pill()

            seg = ctk.CTkSegmentedButton(
                row, values=["Плавная", "Нормальная", "Быстрая"], command=_speed,
                font=self._font(9, "bold"), height=self._s(30), corner_radius=self._s(9),
                border_width=0, fg_color=COLORS["secondary"], selected_color=COLORS["accent"],
                selected_hover_color=COLORS["accent_hover"], unselected_color=COLORS["secondary"],
                unselected_hover_color=COLORS["secondary_hover"], text_color=COLORS["text"],
                bg_color="transparent",
            )
            seg.set(self.animation_speed_var.get())
            seg.pack(side="left")
            ctk.CTkSwitch(
                tune.inner, text="Отключать пульсацию при запущенном процессе",
                variable=self.disable_pulse_when_running_var,
                command=lambda: (self._save_settings(), self._draw_status_pill()),
                progress_color=COLORS["accent"], fg_color=COLORS["surface_alt"],
                button_color=COLORS["text"], button_hover_color=COLORS["accent_hover"],
                text_color=COLORS["text"], font=self._font(9),
            ).pack(anchor="w")
            presets = (
                ("Волна и пульс (Classic Wave)", "8-слойный осциллограф-волна со сканером и плавный пульс индикаторов."),
                ("Неоновый сканер (Cyber Scanner)", "Тактический радар с лучом, матричным дождём и лазерным сканером."),
                ("Пружинный отклик (Spring Bounce)", "28 столбцов эквалайзера с физикой инерции и упругое меню."),
                ("Пульсирующий неон (Neon Pulse)", "Двойная неоновая ДНК-спираль с частицами и светящимися контурами."),
                ("Мягкий дрейф (Soft Glide)", "Шелковые ленты северного сияния и плавное скольжение."),
                ("Энергичный турбо (Turbo Snap)", "Зеркальный спектр, ударные волны и строб-индикаторы."),
                ("Минимализм без анимаций (Static Clean)", "Полное отключение анимаций и мгновенный отклик."),
            )
            for title_p, desc in presets:
                is_cur = ((not self.animations_enabled_var.get() and "Static" in title_p)
                          or (self.animations_enabled_var.get() and self.animation_preset_var.get() == title_p))
                uc = RoundedCard(page, bg_color=COLORS["surface"],
                                 border_color=COLORS["border_focus"] if is_cur else COLORS["border"],
                                 parent_bg=COLORS["bg"], radius=card_rad, padx=self._s(14),
                                 pady=self._s(10), interactive_hover=True)
                uc.pack(fill="x", pady=(0, self._s(8)))
                ctk.CTkRadioButton(
                    uc.inner, text=title_p, variable=self.animation_preset_var, value=title_p,
                    command=lambda t=title_p: self._select_animation_preset(t),
                    fg_color=COLORS["accent"], hover_color=COLORS["accent_hover"],
                    border_color=COLORS["border"], text_color=COLORS["text"],
                    font=self._font(9, "bold"), radiobutton_width=self._s(18),
                    radiobutton_height=self._s(18),
                ).pack(anchor="w")
                ctk.CTkLabel(uc.inner, text=desc, text_color=COLORS["text_muted"], font=self._font(8),
                             wraplength=self._s(400), justify="left",
                             anchor="w").pack(anchor="w", fill="x", pady=(self._s(3), 0))
            ctk.CTkFrame(page, fg_color="transparent", height=self._s(12)).pack(fill="x")

        def _build_utils_page() -> None:
            page = pages["utilities"]
            _head(page, "Утилиты и сеть",
                  "Обслуживание процессов, списков доменов, настроек и окна лаунчера.")
            lf = RoundedCard(page, bg_color=COLORS["surface"], border_color=COLORS["border_focus"],
                             parent_bg=COLORS["bg"], radius=card_rad, padx=self._s(14), pady=self._s(12))
            lf.pack(fill="x", pady=(0, self._s(10)))
            switch = dict(progress_color=COLORS["accent"], fg_color=COLORS["surface_alt"],
                          button_color=COLORS["text"], button_hover_color=COLORS["accent_hover"],
                          text_color=COLORS["text"], font=self._font(9))
            ctk.CTkSwitch(lf.inner, text="Подсвечивать ошибки и предупреждения",
                          variable=self.log_highlight_keywords_var,
                          command=lambda: (self._save_settings(), self._rehighlight_existing_log()),
                          **switch).pack(anchor="w")
            ctk.CTkSwitch(lf.inner, text="Метки времени [HH:MM:SS] в логе",
                          variable=self.log_timestamps_var, command=self._save_settings,
                          **switch).pack(anchor="w", pady=(self._s(8), 0))
            keep_bg = tk.BooleanVar(value=self.close_action_var.get() == "keep_background")

            def _keep_toggle() -> None:
                self.close_action_var.set("keep_background" if keep_bg.get() else "stop_all")
                self._save_settings()

            ctk.CTkSwitch(lf.inner, text="Оставлять процессы в фоне при закрытии",
                          variable=keep_bg, command=_keep_toggle,
                          **switch).pack(anchor="w", pady=(self._s(8), 0))
            ctk.CTkSwitch(lf.inner, text="Автоустановка qrcode/Pillow при запуске (не нужно для QR)",
                          variable=self.qr_auto_install_var, command=self._save_settings,
                          **switch).pack(anchor="w", pady=(self._s(8), 0))

            groups = [
                ("Процессы и сеть", [
                    ("Завершить работу winws2", "Завершить", lambda: self.terminate_winws2_force(self)),
                    ("Очистить DNS-кэш Windows", "Очистить DNS", lambda: self._flush_dns_cache(self)),
                    ("Проверить доступность узлов", "Проверить сеть", lambda: self._check_endpoints_reachability(self)),
                    ("Сетевые интерфейсы и IP", "Показать сеть", lambda: self._show_network_adapters_info(self)),
                    ("Быстрый перезапуск winws2", "Перезапустить", lambda: self._restart_winws2_process(self)),
                    ("QR-код ссылки TG WS прокси", "Показать QR", lambda: self._show_tg_proxy_qr(self)),
                ]),
                ("Списки доменов и файлы", [
                    ("Аудит списков доменов (.txt)", "Проверить", lambda: self._audit_domain_lists(self)),
                    ("Удалить пустые строки в списках", "Очистить", lambda: self._clean_empty_lines_in_lists(self)),
                    ("Удалить дубликаты доменов", "Убрать дубли", lambda: self._deduplicate_domain_lists(self)),
                    ("Проверка целостности EXE и Lua", "Проверить", lambda: self._check_lua_and_exe_integrity(self)),
                ]),
                ("Настройки и окно", [
                    ("Копировать команду запуска", "Копировать", lambda: self._copy_launch_command(self)),
                    ("Резервная копия настроек", "Создать .bak", lambda: self._backup_settings_file(self)),
                    ("Экспорт журнала логов в файл", "Сохранить лог", lambda: self._export_log_to_file(self)),
                    ("Закрепить окно поверх всех", "Поверх окон", lambda: self._toggle_topmost_window(self)),
                    ("Сбросить размер главного окна", "Сбросить", lambda: self._reset_window_geometry(self)),
                    ("Открыть папку файла настроек", "Открыть", lambda: self._open_settings_json_folder(self)),
                    ("Сводка состояния лаунчера", "Сводка", lambda: self._show_launcher_diagnostics_summary(self)),
                    ("Установить Python / pip / qrcode", "Установить", lambda: self._open_dependency_installer(self)),
                ]),
            ]
            for gtitle, rows in groups:
                ctk.CTkLabel(page, text=gtitle.upper(), text_color=COLORS["text_muted"],
                             font=self._font(8, "bold"), anchor="w").pack(anchor="w",
                                                                          pady=(self._s(8), self._s(6)))
                for title_u, btn_text, cmd in rows:
                    ur = RoundedCard(page, bg_color=COLORS["surface"], border_color=COLORS["border"],
                                     parent_bg=COLORS["bg"], radius=card_rad, padx=self._s(14),
                                     pady=self._s(8), interactive_hover=True)
                    ur.pack(fill="x", pady=(0, self._s(8)))
                    ctk.CTkLabel(ur.inner, text=title_u, text_color=COLORS["text"],
                                 font=self._font(9, "bold"), anchor="w").pack(side="left")
                    RoundedButton(ur.inner, text=btn_text, command=cmd, bg_color=COLORS["accent"],
                                  hover_color=COLORS["accent_hover"],
                                  pressed_color=COLORS["accent_pressed"], radius=self._s(8),
                                  padx=self._s(12), pady=self._s(6),
                                  font=("Segoe UI", self._f(8), "bold"),
                                  parent_bg=COLORS["surface"]).pack(side="right")
            ctk.CTkFrame(page, fg_color="transparent", height=self._s(12)).pack(fill="x")

        def _build_quick_access_page() -> None:
            page = pages["quick_access"]
            _head(page, "бысрый доступ",
                  "Все горячие клавиши и быстрые команды управления лаунчером.")
            hotkeys = [
                ("Ctrl + S  /  F9", "Запустить или остановить winws2", self._hotkey_start_stop),
                ("Ctrl + R  /  F5", "Перезапустить winws2", self._hotkey_restart),
                ("Ctrl + M", "Открыть / закрыть боковое меню", self.toggle_custom_drawer),
                ("Ctrl + K", "Поиск раздела в боковом меню", lambda: self._on_ctrl_k()),
                ("Ctrl + F", "Поиск по тексту в логе или аргументах", self._hotkey_find),
                ("Ctrl + L", "Очистить журнал (лог)", self.clear_log),
                ("Ctrl + Shift + C", "Копировать весь лог в буфер", self.copy_log),
                ("Ctrl + Shift + S", "Сохранить (экспортировать) лог в файл", lambda: self._export_log_to_file(self)),
                ("Ctrl + G", "Сгенерировать секрет MTProto (dd) и скопировать", lambda: self._generate_tg_secret("dd")),
                ("Esc", "Закрыть боковое меню / строку поиска", self._on_escape),
            ]
            for combo, desc, action in hotkeys:
                hc = RoundedCard(page, bg_color=COLORS["surface"], border_color=COLORS["border"],
                                 parent_bg=COLORS["bg"], radius=card_rad, padx=self._s(14),
                                 pady=self._s(10), interactive_hover=True)
                hc.pack(fill="x", pady=(0, self._s(8)))
                left = ctk.CTkFrame(hc.inner, fg_color="transparent")
                left.pack(side="left", fill="x", expand=True)
                ctk.CTkLabel(left, text=combo, fg_color=COLORS["surface_alt"],
                             corner_radius=self._s(8), text_color=COLORS["accent_hover"],
                             font=("Consolas", self._f(9), "bold"),
                             padx=self._s(10), pady=self._s(4)).pack(side="left", padx=(0, self._s(12)))
                ctk.CTkLabel(left, text=desc, text_color=COLORS["text"],
                             font=self._font(9), anchor="w").pack(side="left")
                if action is not None:
                    RoundedButton(
                        hc.inner, text="Выполнить", command=action,
                        bg_color=COLORS["secondary"], hover_color=COLORS["secondary_hover"],
                        pressed_color=COLORS["secondary_pressed"], border_color=COLORS["border"],
                        radius=self._s(8), padx=self._s(10), pady=self._s(5),
                        font=("Segoe UI", self._f(8), "bold"), parent_bg=COLORS["surface"],
                    ).pack(side="right")
            ctk.CTkFrame(page, fg_color="transparent", height=self._s(12)).pack(fill="x")

        def _build_log_saving_page() -> None:
            page = pages["log_saving"]
            _head(page, "сохранение логов",
                  "Автоматическая запись журнала в файл. По умолчанию автосохранение выключено.")
            sw_card = RoundedCard(page, bg_color=COLORS["surface"], border_color=COLORS["border_focus"],
                                  parent_bg=COLORS["bg"], radius=card_rad, padx=self._s(14), pady=self._s(12))
            sw_card.pack(fill="x", pady=(0, self._s(12)))
            switch = dict(progress_color=COLORS["accent"], fg_color=COLORS["surface_alt"],
                          button_color=COLORS["text"], button_hover_color=COLORS["accent_hover"],
                          text_color=COLORS["text"])
            ctk.CTkSwitch(
                sw_card.inner,
                text="Автоматически сохранять лог в файл",
                variable=self.log_autosave_enabled_var,
                command=self._save_settings,
                font=self._font(10, "bold"),
                **switch,
            ).pack(anchor="w")
            ctk.CTkLabel(
                sw_card.inner,
                text="Когда включено, при каждом закрытии программы лог сохраняется в выбранную папку как ДД-ММ-ГГГГ_ЧЧ-ММ-СС.txt.",
                text_color=COLORS["text_muted"], font=self._font(9), anchor="w",
                justify="left", wraplength=self._s(440),
            ).pack(anchor="w", pady=(self._s(6), 0))

            p_card = RoundedCard(page, bg_color=COLORS["surface"], border_color=COLORS["border"],
                                 parent_bg=COLORS["bg"], radius=card_rad, padx=self._s(14), pady=self._s(14))
            p_card.pack(fill="x", pady=(0, self._s(12)))
            p_card.inner.columnconfigure(1, weight=1)
            ctk.CTkLabel(p_card.inner, text="Папка для логов", text_color=COLORS["text_muted"],
                         font=self._font(9), anchor="w").grid(row=0, column=0, sticky="w",
                                                              padx=(0, self._s(10)), pady=(0, self._s(8)))
            RoundedEntry(p_card.inner, textvariable=self.log_autosave_path_var,
                         radius=self._s(8), height=self._s(34),
                         parent_bg=COLORS["surface"], font=("Consolas", self._f(9))).grid(
                row=0, column=1, sticky="ew", padx=(0, self._s(8)), pady=(0, self._s(8)))
            RoundedButton(
                p_card.inner, text="Обзор...", command=self._browse_log_autosave_path,
                bg_color=COLORS["accent"], hover_color=COLORS["accent_hover"],
                pressed_color=COLORS["accent_pressed"], radius=self._s(8),
                padx=self._s(12), pady=self._s(7), font=("Segoe UI", self._f(9), "bold"),
                parent_bg=COLORS["surface"],
            ).grid(row=0, column=2, pady=(0, self._s(8)))

            act = ctk.CTkFrame(page, fg_color="transparent")
            act.pack(fill="x", pady=(0, self._s(12)))
            sec_btn = dict(bg_color=COLORS["secondary"], hover_color=COLORS["secondary_hover"],
                           pressed_color=COLORS["secondary_pressed"], border_color=COLORS["border"],
                           radius=btn_rad, padx=self._s(12), pady=self._s(9),
                           font=("Segoe UI", self._f(9)), parent_bg=COLORS["bg"])
            RoundedButton(act, text="📂 Открыть папку лога", command=self._open_log_autosave_folder,
                          **sec_btn).pack(side="left", padx=(0, self._s(8)))
            RoundedButton(act, text="💾 Сохранить текущий лог сейчас",
                          command=lambda: self._export_log_to_file(self),
                          **sec_btn).pack(side="left")
            ctk.CTkFrame(page, fg_color="transparent", height=self._s(12)).pack(fill="x")

        _safe_build(pages["paths_launch"], _build_paths_page)
        _safe_build(pages["quick_access"], _build_quick_access_page)
        _safe_build(pages["log_saving"], _build_log_saving_page)
        _safe_build(pages["colors"], _build_colors_page)
        _safe_build(pages["tgws"], _build_tg_page)
        _safe_build(pages["animations"], _build_animations_page)
        _safe_build(pages["utilities"], _build_utils_page)
        area.bind_tree()
        _show_section(self._drawer_active_tab)
        self.after_idle(area.sync)
        self.after(60, area.sync)

        prof = get_anim_profile()
        if animate and prof["key"] != "static":
            start_off = self._s(64)
            prog = [0.0]

            def _slide() -> None:
                self._drawer_anim_job = None
                if not self._drawer_open or not area.canvas.winfo_exists():
                    return
                step = (0.26 if prof["key"] == "turbo"
                        else (0.13 if prof["key"] == "soft" else 0.19)) * max(0.6, ACTIVE_ANIM_SPEED)
                prog[0] = min(1.0, prog[0] + step)
                eased = _ease_out_back(prog[0]) if prof["key"] == "spring" else _ease_out_cubic(prog[0])
                area.set_offset(int(round(start_off * (1.0 - eased))))
                if prog[0] < 1.0:
                    self._drawer_anim_job = self.after(14, _slide)
                else:
                    area.set_offset(0)
                    area.sync()

            area.set_offset(start_off)
            self._drawer_anim_job = self.after(14, _slide)

            def _force() -> None:
                if self._drawer_open and area.canvas.winfo_exists():
                    area.set_offset(0)
                    area.sync()

            self.after(600, _force)

    # ------------------------- Закрытие -------------------------
    def _on_close(self) -> None:
        release_bootstrap_lock()
        if self.close_action_var.get() == "keep_background":
            self._save_settings()
            self._save_log_on_close()
            self.destroy()
            return
        if self.process and self.process.poll() is None:
            self.stop_process()
        self.stop_tg_proxy()
        self._save_settings()
        self._save_log_on_close()
        self.destroy()


# ===========================================================================
# Точка входа: сначала права (с обязательным выходом), потом один экземпляр.
# ===========================================================================
if __name__ == "__main__":
    require_admin()                      # при перезапуске через UAC процесс ЗАВЕРШАЕТСЯ
    if not acquire_single_instance():    # второе окно не создаём
        activate_existing_window()
        sys.exit(0)
    try:
        app = WinWS2Launcher()
        app.mainloop()
    finally:
        release_single_instance()
        release_bootstrap_lock()