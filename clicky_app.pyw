import os
import sys
import time
import json
import math
import glob
import struct
import shutil
import hashlib
import winreg
import random
import base64
import ctypes
import threading
import subprocess
import webbrowser
import winsound
import asyncio
import queue
import io
import re
import difflib
import http.client
import urllib.request
import urllib.parse
import urllib.error
import numpy as np
import sounddevice as sd
from scipy.io.wavfile import write as wav_write, read as wav_read
from PyQt6.QtCore import Qt, QTimer, QObject, pyqtSignal, QPointF, QBuffer, QIODevice
from PyQt6.QtGui import (
    QPainter, QColor, QBrush, QPen, QRadialGradient, QPainterPath,
    QPolygonF, QCursor, QGuiApplication, QImage, QIcon, QPixmap
)
from PyQt6.QtWidgets import (
    QApplication, QWidget, QMainWindow, QDialog, QStackedWidget,
    QFrame, QTextEdit, QListWidget, QHBoxLayout, QVBoxLayout,
    QGridLayout, QLabel, QLineEdit, QPushButton, QComboBox,
    QScrollArea, QSlider, QColorDialog, QMenu, QInputDialog,
    QToolTip, QSystemTrayIcon, QProgressBar, QFileDialog
)

BASE_DIR = os.path.join(os.environ["USERPROFILE"], "CommandCenter")
os.makedirs(BASE_DIR, exist_ok=True)
GROQ_KEY_FILE = os.path.join(BASE_DIR, "groq_key.txt")
GEMINI_KEY_FILE = os.path.join(BASE_DIR, "gemini_key.txt")
MEM_FILE = os.path.join(BASE_DIR, "clicky_memory.json")
STATE_FILE = os.path.join(BASE_DIR, "clicky_v30_state.json")
TASKS_FILE = os.path.join(BASE_DIR, "clicky_tasks.json")
BOND_FILE = os.path.join(BASE_DIR, "clicky_bond.json")
SNIPPETS_FILE = os.path.join(BASE_DIR, "clicky_snippets.json")
TROPHIES_FILE = os.path.join(BASE_DIR, "clicky_trophies.json")
WIDGETS_DIR = os.path.join(BASE_DIR, "widgets")
os.makedirs(WIDGETS_DIR, exist_ok=True)

DOT = chr(46)
API_GROQ = "api" + DOT + "groq" + DOT + "com"
GEN_GOOGLE = "generativelanguage" + DOT + "googleapis" + DOT + "com"
APP_VERSION = "8.0"
UPDATE_MANIFEST_URL = "https://clicky-zerkz.netlify.app"
SOUNDBOARD_DIR = os.path.join(BASE_DIR, "soundboard")
EA_WEBHOOK_URL = ""
DEFAULT_DISCORD_CLIENT_ID = "1588134758557163625"

_GROQ_CONN = None
_GROQ_LOCK = threading.Lock()
_CHAT_HISTORY = []
_CACHED_GROQ_FAST = None
_CACHED_GROQ_SMART = None
_MIC_LOCK = threading.Lock()
_wake_abort = threading.Event()
_SFX_CACHE = {}
_FOCUS_AUDIO_ON = [False]
_TTS_QUEUE = queue.Queue()

_winmm = ctypes.windll.winmm
_winmm.mciSendStringW.argtypes = [ctypes.c_wchar_p, ctypes.c_wchar_p, ctypes.c_uint, ctypes.c_void_p]
_winmm.mciSendStringW.restype = ctypes.c_uint


def _winmm_cmd(cmd, ret_len=0):
    buf = ctypes.create_unicode_buffer(ret_len) if ret_len > 0 else None
    rc = _winmm.mciSendStringW(cmd, buf, ret_len, None)
    return rc, (buf.value if buf is not None else "")


def _wav_rms(wav_path):
    try:
        _, data = wav_read(wav_path)
        arr = data.astype(np.float32)
        if arr.ndim > 1:
            arr = arr[:, 0]
        if arr.size == 0:
            return 0.0
        return float(np.sqrt(np.mean(arr * arr)))
    except Exception:
        return 0.0


def _build_wav_bytes(samples_float, sr=22050):
    pcm = np.clip(samples_float * 32767.0, -32767.0, 32767.0).astype(np.int16)
    bio = io.BytesIO()
    wav_write(bio, sr, pcm)
    return bio.getvalue()


def play_clicky_sfx(kind, orb=None):
    try:
        if kind not in _SFX_CACHE:
            sr = 22050
            if kind == "listen":
                t1 = np.linspace(0, 0.075, int(sr * 0.075), False)
                t2 = np.linspace(0, 0.095, int(sr * 0.095), False)
                s1 = np.sin(2 * np.pi * 587.33 * t1) * np.hanning(len(t1)) * 0.22
                s2 = np.sin(2 * np.pi * 880.00 * t2) * np.hanning(len(t2)) * 0.22
                _SFX_CACHE[kind] = _build_wav_bytes(np.concatenate([s1, s2]), sr)
            elif kind == "boing":
                t = np.linspace(0, 0.085, int(sr * 0.085), False)
                freq = np.linspace(260.0, 460.0, len(t))
                phase = 2 * np.pi * np.cumsum(freq) / sr
                env = np.linspace(1.0, 0.0, len(t)) ** 1.4
                _SFX_CACHE[kind] = _build_wav_bytes(np.sin(phase) * env * 0.16, sr)
            else:
                t1 = np.linspace(0, 0.06, int(sr * 0.06), False)
                t2 = np.linspace(0, 0.09, int(sr * 0.09), False)
                s1 = np.sin(2 * np.pi * 659.25 * t1) * np.hanning(len(t1)) * 0.18
                s2 = np.sin(2 * np.pi * 987.77 * t2) * np.hanning(len(t2)) * 0.18
                _SFX_CACHE[kind] = _build_wav_bytes(np.concatenate([s1, s2]), sr)
        winsound.PlaySound(_SFX_CACHE[kind], winsound.SND_MEMORY | winsound.SND_ASYNC)
    except Exception:
        pass


# --- Persistent Long-Term Memory ---
def load_memory():
    default_facts = ["The user's own username is NOT friend; friend (Carrot) is the user's friend."]
    try:
        if os.path.exists(MEM_FILE):
            data = json.loads(open(MEM_FILE, "r", encoding="utf-8").read())
            if isinstance(data, list) and data:
                return data
    except Exception:
        pass
    save_memory(default_facts)
    return default_facts


def save_memory(facts):
    try:
        open(MEM_FILE, "w", encoding="utf-8").write(json.dumps(facts[-40:], indent=2))
    except Exception:
        pass


def add_memory_fact(fact):
    facts = load_memory()
    clean = fact.strip().rstrip(".") + "."
    if clean not in facts:
        facts.append(clean)
        save_memory(facts)


# --- Canonical Neural + SAPI Speech Engine ---
_NEURAL_VOICES = {
    "Kid (Ana Neural)": ("en-US-AnaNeural", "+4%", "+6Hz"),
    "Playful Kid (Maisie Neural)": ("en-GB-MaisieNeural", "+5%", "+5Hz"),
    "Chill Teen (Guy Neural)": ("en-US-GuyNeural", "+6%", "+4Hz"),
    "Hype Co-Pilot (Aria Neural)": ("en-US-AriaNeural", "+8%", "+4Hz"),
}


def _play_mp3_winmm(mp3_path):
    alias = f"clicky_tts_{threading.get_ident()}_{int(time.time()*1000)}"
    try:
        ap = os.path.abspath(mp3_path)
        rc, _ = _winmm_cmd(f'open "{ap}" type mpegvideo alias {alias}')
        if rc != 0:
            return False
        _winmm_cmd(f"play {alias} wait")
        _winmm_cmd(f"close {alias}")
        return True
    except Exception:
        _winmm_cmd(f"close {alias}")
        return False


def _tts_daemon():
    sp = None
    try:
        import pythoncom, win32com.client
        pythoncom.CoInitialize()
        sp = win32com.client.Dispatch("SAPI.SpVoice")
        sp.Volume = 100
    except Exception:
        sp = None

    while True:
        clean, voice_pref, rate = _TTS_QUEUE.get()
        while not _TTS_QUEUE.empty():
            try:
                clean, voice_pref, rate = _TTS_QUEUE.get_nowait()
            except Exception:
                break

        played = False
        out_mp3 = os.path.join(BASE_DIR, f"tts_{int(time.time()*1000)}.mp3")
        try:
            import edge_tts
            v_id, base_rate, v_pitch = _NEURAL_VOICES.get(voice_pref, ("en-US-AnaNeural", "+4%", "+6Hz"))
            if "Zira" in voice_pref:
                v_id, base_rate, v_pitch = ("en-US-AriaNeural", "+6%", "+4Hz")
            elif "David" in voice_pref:
                v_id, base_rate, v_pitch = ("en-US-AnaNeural", "+4%", "+6Hz")
            rate_pct = max(-35, min(60, (int(rate) - 2) * 8 + int(base_rate.rstrip("%"))))
            v_rate = f"{rate_pct:+d}%"

            async def _gen_neural():
                comm = edge_tts.Communicate(clean, v_id, rate=v_rate, pitch=v_pitch)
                await comm.save(out_mp3)

            asyncio.run(asyncio.wait_for(_gen_neural(), timeout=4.5))
            if os.path.exists(out_mp3) and os.path.getsize(out_mp3) > 200:
                played = _play_mp3_winmm(out_mp3)
        except Exception:
            played = False
        finally:
            if os.path.exists(out_mp3):
                try:
                    os.remove(out_mp3)
                except Exception:
                    pass

        if played:
            continue

        if sp is not None:
            try:
                sp.Rate = max(-10, min(10, int(rate) + 1))
                sp.Speak("", 2)
                sp.Speak(f'<pitch absmiddle="+24">{clean}</pitch>', 1 | 8)
                continue
            except Exception:
                pass
        try:
            gender = "Female" if ("Zira" in voice_pref or "Ana" in voice_pref or "Aria" in voice_pref or "Maisie" in voice_pref) else "Male"
            ps = (
                "Add-Type -AssemblyName System.Speech; "
                "$s = New-Object System.Speech.Synthesis.SpeechSynthesizer; "
                f"$s.Rate = {int(rate)}; "
                f"try {{ $s.SelectVoiceByHints([System.Speech.Synthesis.VoiceGender]::{gender}) }} catch {{}}; "
                f'$s.Speak("{clean}")'
            )
            subprocess.run(["powershell", "-NoProfile", "-WindowStyle", "Hidden", "-Command", ps], creationflags=0x08000000)
        except Exception:
            pass


threading.Thread(target=_tts_daemon, daemon=True).start()


def speak_text(text, voice_pref="Kid (Ana Neural)", rate=2):
    clean = " ".join("".join(ch if (32 <= ord(ch) < 127 and ch not in '"\\|`$<>') else " " for ch in str(text)).split())[:420]
    if clean:
        _TTS_QUEUE.put((clean, voice_pref, rate))


# --- Win32 Input, Clipboard, Shortcuts & Window Helpers ---
def _get_clipboard_text():
    try:
        u = ctypes.windll.user32
        k32 = ctypes.windll.kernel32
        u.GetClipboardData.restype = ctypes.c_void_p
        k32.GlobalLock.argtypes = [ctypes.c_void_p]
        k32.GlobalLock.restype = ctypes.c_void_p
        k32.GlobalUnlock.argtypes = [ctypes.c_void_p]
        if u.OpenClipboard(0):
            try:
                h = u.GetClipboardData(13)
                if h:
                    p = k32.GlobalLock(h)
                    if p:
                        try:
                            return ctypes.wstring_at(p).strip()
                        finally:
                            k32.GlobalUnlock(h)
            finally:
                u.CloseClipboard()
    except Exception:
        pass
    return ""


def _set_clipboard_text(text):
    try:
        u = ctypes.windll.user32
        k32 = ctypes.windll.kernel32
        k32.GlobalAlloc.argtypes = [ctypes.c_uint, ctypes.c_size_t]
        k32.GlobalAlloc.restype = ctypes.c_void_p
        k32.GlobalLock.argtypes = [ctypes.c_void_p]
        k32.GlobalLock.restype = ctypes.c_void_p
        k32.GlobalUnlock.argtypes = [ctypes.c_void_p]
        u.SetClipboardData.argtypes = [ctypes.c_uint, ctypes.c_void_p]
        u.SetClipboardData.restype = ctypes.c_void_p
        data = (str(text) + "\x00").encode("utf-16-le")
        if u.OpenClipboard(0):
            try:
                u.EmptyClipboard()
                h = k32.GlobalAlloc(0x0042, len(data))
                if h:
                    p = k32.GlobalLock(h)
                    if p:
                        ctypes.memmove(p, data, len(data))
                        k32.GlobalUnlock(h)
                        u.SetClipboardData(13, h)
                        return True
            finally:
                u.CloseClipboard()
    except Exception:
        pass
    return False


def _send_vk(vk_code):
    try:
        u = ctypes.windll.user32
        u.keybd_event(vk_code, 0, 0, 0)
        time.sleep(0.02)
        u.keybd_event(vk_code, 0, 2, 0)
    except Exception:
        pass


def win32_click_at(lx, ly):
    try:
        user32 = ctypes.windll.user32
        primary = QGuiApplication.primaryScreen()
        dpr = primary.devicePixelRatio() if primary else 1.0
        px, py = int(lx * dpr), int(ly * dpr)
        user32.SetCursorPos(px, py)
        time.sleep(0.03)
        user32.mouse_event(0x0002, 0, 0, 0, 0)
        time.sleep(0.02)
        user32.mouse_event(0x0004, 0, 0, 0, 0)
        return True
    except Exception:
        return False


def win32_type_text(text_to_type):
    try:
        user32 = ctypes.windll.user32
        INPUT_KEYBOARD = 1
        KEYEVENTF_UNICODE = 0x0004
        KEYEVENTF_KEYUP = 0x0002

        class KEYBDINPUT(ctypes.Structure):
            _fields_ = [
                ("wVk", ctypes.c_ushort), ("wScan", ctypes.c_ushort),
                ("dwFlags", ctypes.c_ulong), ("time", ctypes.c_ulong),
                ("dwExtraInfo", ctypes.POINTER(ctypes.c_ulong))
            ]

        class INPUT(ctypes.Structure):
            _fields_ = [("type", ctypes.c_ulong), ("ki", KEYBDINPUT), ("pad", ctypes.c_ubyte * 8)]

        time.sleep(0.12)
        for ch in text_to_type:
            code = ord(ch)
            inp_down = INPUT(type=INPUT_KEYBOARD, ki=KEYBDINPUT(0, code, KEYEVENTF_UNICODE, 0, None))
            inp_up = INPUT(type=INPUT_KEYBOARD, ki=KEYBDINPUT(0, code, KEYEVENTF_UNICODE | KEYEVENTF_KEYUP, 0, None))
            user32.SendInput(1, ctypes.byref(inp_down), ctypes.sizeof(INPUT))
            user32.SendInput(1, ctypes.byref(inp_up), ctypes.sizeof(INPUT))
            time.sleep(0.008)
        return True
    except Exception:
        return False


def toggle_pin_foreground_window():
    try:
        u = ctypes.windll.user32
        u.GetForegroundWindow.restype = ctypes.c_void_p
        u.GetWindowLongW.argtypes = [ctypes.c_void_p, ctypes.c_int]
        u.GetWindowLongW.restype = ctypes.c_long
        u.SetWindowPos.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint]
        hwnd = u.GetForegroundWindow()
        if not hwnd:
            return None, False
        pid = ctypes.c_ulong()
        u.GetWindowThreadProcessId(hwnd, ctypes.byref(pid))
        if pid.value == os.getpid():
            return None, False
        buf = ctypes.create_unicode_buffer(256)
        u.GetWindowTextW(hwnd, buf, 256)
        title = (buf.value or "").strip() or "Active Window"
        is_top = bool(u.GetWindowLongW(hwnd, -20) & 0x00000008)
        target_pos = ctypes.c_void_p(-2 if is_top else -1)
        u.SetWindowPos(hwnd, target_pos, 0, 0, 0, 0, 0x0001 | 0x0002)
        return title, (not is_top)
    except Exception:
        return None, False


def launch_desktop_shortcut(spoken):
    raw = re.sub(r"^(hey\s+|yo\s+)?(clicky[\s,]+)?(can\s+you\s+|could\s+you\s+|please\s+)*", "", spoken.lower().strip(" ?!."))
    target = re.sub(r"^(open|launch|start|run)\s+(up\s+|the\s+|my\s+)?", "", raw).strip()
    if not target:
        return None

    user_p = os.environ.get("USERPROFILE", "")
    local_app = os.environ.get("LOCALAPPDATA", "")
    known = {
        "steam": [r"C:\Program Files (x86)\Steam\steam.exe", r"C:\Program Files\Steam\steam.exe"],
        "discord": glob.glob(os.path.join(local_app, "Discord", "app-*", "Discord.exe")) + [os.path.join(local_app, "Discord", "Update.exe")],
        "spotify": [os.path.join(os.environ.get("APPDATA", ""), "Spotify", "Spotify.exe")],
        "chrome": [r"C:\Program Files\Google\Chrome\Application\chrome.exe", r"C:\Program Files (x86)\Google\Chrome\Application\chrome.exe"],
        "edge": [r"C:\Program Files (x86)\Microsoft\Edge\Application\msedge.exe"],
        "notepad": ["notepad.exe"],
        "calculator": ["calc.exe"],
        "task manager": ["taskmgr.exe"],
        "settings": ["ms-settings:"],
        "downloads": [os.path.join(user_p, "Downloads")],
        "desktop": [os.path.join(user_p, "Desktop")],
        "documents": [os.path.join(user_p, "Documents")],
    }
    for k, paths in known.items():
        if k == target or k in target:
            for pth in paths:
                if pth.endswith(".exe") and os.path.sep in pth and not os.path.exists(pth):
                    continue
                try:
                    os.startfile(pth)
                    return k.title()
                except Exception:
                    pass

    search_dirs = [
        os.path.join(user_p, "Desktop"),
        os.path.join(user_p, "OneDrive", "Desktop"),
        r"C:\Users\Public\Desktop",
        os.path.join(os.environ.get("APPDATA", ""), r"Microsoft\Windows\Start Menu\Programs"),
        r"C:\ProgramData\Microsoft\Windows\Start Menu\Programs",
    ]
    best_path, best_name = None, None
    for d in search_dirs:
        if not os.path.exists(d):
            continue
        for root_d, _, files in os.walk(d):
            for fn in files:
                if not fn.lower().endswith((".lnk", ".url", ".exe")):
                    continue
                stem = os.path.splitext(fn)[0].lower()
                if target == stem or target in stem or stem in target:
                    best_path = os.path.join(root_d, fn)
                    best_name = os.path.splitext(fn)[0]
                    if target == stem:
                        break
            if best_path and target == best_name.lower():
                break

    if best_path:
        try:
            os.startfile(best_path)
            return best_name
        except Exception:
            pass

    for root_hive in (winreg.HKEY_CURRENT_USER, winreg.HKEY_LOCAL_MACHINE):
        try:
            with winreg.OpenKey(root_hive, rf"SOFTWARE\Microsoft\Windows\CurrentVersion\App Paths\{target}.exe") as k:
                exe_val, _ = winreg.QueryValueEx(k, "")
                if exe_val and os.path.exists(exe_val.strip('"')):
                    os.startfile(exe_val.strip('"'))
                    return target.title()
        except Exception:
            pass
    return None


def close_desktop_app(spoken):
    raw = re.sub(r"^(hey\s+|yo\s+)?(clicky[\s,]+)?(can\s+you\s+|could\s+you\s+|please\s+)*", "", spoken.lower().strip(" ?!."))
    target = re.sub(r"^(close|quit|exit|kill|stop)\s+(out\s+of\s+|the\s+|my\s+)?", "", raw).strip()
    if not target or "clicky" in target:
        return None

    u = ctypes.windll.user32
    k32 = ctypes.windll.kernel32
    matched_pids = set()
    matched_title = None

    @ctypes.WINFUNCTYPE(ctypes.c_bool, ctypes.c_void_p, ctypes.c_void_p)
    def _enum_win(hwnd, lparam):
        nonlocal matched_title
        if not u.IsWindowVisible(hwnd):
            return True
        tb = ctypes.create_unicode_buffer(256)
        u.GetWindowTextW(hwnd, tb, 256)
        w_title = (tb.value or "").strip()
        pid = ctypes.c_ulong()
        u.GetWindowThreadProcessId(hwnd, ctypes.byref(pid))
        if not pid.value or pid.value == os.getpid():
            return True

        proc_name = ""
        hp = k32.OpenProcess(0x0400 | 0x0010, False, pid.value)
        if hp:
            try:
                pbuf = ctypes.create_unicode_buffer(512)
                sz = ctypes.c_ulong(512)
                if k32.QueryFullProcessImageNameW(hp, 0, pbuf, ctypes.byref(sz)):
                    proc_name = os.path.splitext(os.path.basename(pbuf.value))[0].lower()
            finally:
                k32.CloseHandle(hp)

        wt_low = w_title.lower()
        t_words = [w for w in target.split() if len(w) > 2]
        if (
            (wt_low and (target in wt_low or wt_low in target or (t_words and all(w in wt_low for w in t_words))))
            or (proc_name and (target in proc_name or proc_name in target))
        ):
            matched_pids.add(pid.value)
            if not matched_title:
                matched_title = w_title or proc_name.title()
            u.PostMessageW(hwnd, 0x0010, 0, 0)
        return True

    u.EnumWindows(_enum_win, 0)

    if matched_pids:
        for p_id in matched_pids:
            subprocess.run(["taskkill", "/F", "/PID", str(p_id), "/T"], creationflags=0x08000000)
        return matched_title or target.title()

    alias_exe = {
        "chrome": "chrome.exe", "discord": "Discord.exe", "steam": "steam.exe",
        "spotify": "Spotify.exe", "edge": "msedge.exe", "notepad": "notepad.exe"
    }
    for k, ex in alias_exe.items():
        if k in target:
            res = subprocess.run(["taskkill", "/F", "/IM", ex, "/T"], capture_output=True, creationflags=0x08000000)
            if res.returncode == 0:
                return k.title()
    return None


# --- Canonical Transcription & Native WinMM Recording ---
def _offline_win_transcribe(wav_path):
    try:
        safe_wav = wav_path.replace("'", "''")
        ps = (
            "Add-Type -AssemblyName System.Speech; "
            "$rec = New-Object System.Speech.Recognition.SpeechRecognitionEngine; "
            "$rec.LoadGrammar((New-Object System.Speech.Recognition.DictationGrammar)); "
            f"$rec.SetInputToWaveFile('{safe_wav}'); "
            "$res = $rec.Recognize(); "
            "if ($res) { $res.Text }"
        )
        out = subprocess.check_output(
            ["powershell", "-NoProfile", "-WindowStyle", "Hidden", "-Command", ps],
            creationflags=0x08000000, timeout=8
        )
        return out.decode("utf-8", errors="ignore").strip()
    except Exception:
        return ""


_GROQ_STT_COOLDOWN_UNTIL = 0.0


def _transcribe_gemini_audio(wav_path, gemini_key):
    if not gemini_key:
        return ""
    try:
        wav_b64 = base64.b64encode(open(wav_path, "rb").read()).decode("ascii")
    except Exception:
        return ""
    payload = {
        "contents": [{
            "parts": [
                {"text": "Transcribe only the exact English words spoken in this audio. Output plain text only, or empty string if only noise or silence."},
                {"inline_data": {"mime_type": "audio/wav", "data": wav_b64}}
            ]
        }],
        "generationConfig": {"temperature": 0.0, "maxOutputTokens": 120}
    }
    for g_model in ('gemini-3.5-transcribe', 'gemini-flash-lite-latest', 'gemini-3.5-flash-lite'):
        try:
            url = f"https://{GEN_GOOGLE}/v1beta/models/{g_model}:generateContent?key={gemini_key}"
            req = urllib.request.Request(
                url,
                data=json.dumps(payload).encode("utf-8"),
                headers={"User-Agent": "Mozilla/5.0", "Content-Type": "application/json"}
            )
            with urllib.request.urlopen(req, timeout=10) as r:
                data = json.loads(r.read().decode("utf-8"))
                parts = data.get("candidates", [{}])[0].get("content", {}).get("parts", [])
                if parts:
                    txt = str(parts[0].get("text", "")).strip()
                    if txt and txt.lower() not in ("silence", "noise", "empty", '""', "none", "[silence]"):
                        return txt
        except Exception:
            continue
    return ""


def transcribe_groq(wav_path, gk):
    global _GROQ_STT_COOLDOWN_UNTIL
    gmk = open(GEMINI_KEY_FILE, "r", encoding="utf-8").read().strip() if os.path.exists(GEMINI_KEY_FILE) else ""
    if gk and time.time() >= _GROQ_STT_COOLDOWN_UNTIL:
        api_url = f"https://{API_GROQ}/openai/v1/audio/transcriptions"
        wav_bytes = open(wav_path, "rb").read()
        for w_model in ("whisper-large-v3-turbo", "whisper-large-v3"):
            boundary = f"----ClickyClean{int(time.time()*1000)}"
            parts = []
            for name, val in [("model", w_model), ("language", "en"), ("temperature", "0")]:
                parts.append(f'--{boundary}\r\nContent-Disposition: form-data; name="{name}"\r\n\r\n{val}\r\n'.encode("utf-8"))
            parts.append(f'--{boundary}\r\nContent-Disposition: form-data; name="file"; filename="mic.wav"\r\nContent-Type: audio/wav\r\n\r\n'.encode("utf-8"))
            parts.append(wav_bytes)
            parts.append(f"\r\n--{boundary}--\r\n".encode("utf-8"))
            req = urllib.request.Request(
                api_url,
                data=b"".join(parts),
                headers={
                    "Authorization": f"Bearer {gk}",
                    "Content-Type": f"multipart/form-data; boundary={boundary}",
                    "User-Agent": "Clicky/8.1"
                }
            )
            try:
                with urllib.request.urlopen(req, timeout=12) as r:
                    return json.loads(r.read().decode("utf-8")).get("text", "").strip()
            except urllib.error.HTTPError as he:
                if he.code == 429:
                    try:
                        ra = int(float(he.headers.get("Retry-After") or 180))
                    except Exception:
                        ra = 180
                    _GROQ_STT_COOLDOWN_UNTIL = time.time() + max(60, min(600, ra))
                    continue
                if he.code in (404, 400):
                    continue
                break
            except Exception:
                continue

    if gmk:
        gem_txt = _transcribe_gemini_audio(wav_path, gmk)
        if gem_txt:
            return gem_txt
    return _offline_win_transcribe(wav_path)


class _WAVEFORMATEX(ctypes.Structure):
    _fields_ = [
        ("wFormatTag", ctypes.c_ushort), ("nChannels", ctypes.c_ushort),
        ("nSamplesPerSec", ctypes.c_ulong), ("nAvgBytesPerSec", ctypes.c_ulong),
        ("nBlockAlign", ctypes.c_ushort), ("wBitsPerSample", ctypes.c_ushort),
        ("cbSize", ctypes.c_ushort),
    ]


class _WAVEHDR(ctypes.Structure):
    _fields_ = [
        ("lpData", ctypes.c_void_p), ("dwBufferLength", ctypes.c_ulong),
        ("dwBytesRecorded", ctypes.c_ulong), ("dwUser", ctypes.c_void_p),
        ("dwFlags", ctypes.c_ulong), ("dwLoops", ctypes.c_ulong),
        ("lpNext", ctypes.c_void_p), ("reserved", ctypes.c_void_p),
    ]


for _fn, _args in (
    ("waveInOpen", [ctypes.POINTER(ctypes.c_void_p), ctypes.c_uint, ctypes.POINTER(_WAVEFORMATEX), ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint]),
    ("waveInPrepareHeader", [ctypes.c_void_p, ctypes.POINTER(_WAVEHDR), ctypes.c_uint]),
    ("waveInAddBuffer", [ctypes.c_void_p, ctypes.POINTER(_WAVEHDR), ctypes.c_uint]),
    ("waveInStart", [ctypes.c_void_p]),
    ("waveInStop", [ctypes.c_void_p]),
    ("waveInReset", [ctypes.c_void_p]),
    ("waveInUnprepareHeader", [ctypes.c_void_p, ctypes.POINTER(_WAVEHDR), ctypes.c_uint]),
    ("waveInClose", [ctypes.c_void_p]),
):
    getattr(_winmm, _fn).argtypes = _args
    getattr(_winmm, _fn).restype = ctypes.c_uint


def _open_winmm_stream(chunk_samples=4410, n_bufs=8):
    wfx = _WAVEFORMATEX(1, 1, 44100, 88200, 2, 16, 0)
    hwi = ctypes.c_void_p()
    if _winmm.waveInOpen(ctypes.byref(hwi), 0xFFFFFFFF, ctypes.byref(wfx), None, None, 0) != 0:
        return None, None, None
    cbytes = chunk_samples * 2
    bufs = [ctypes.create_string_buffer(cbytes) for _ in range(n_bufs)]
    hdrs = [_WAVEHDR(ctypes.addressof(b), cbytes, 0, None, 0, 0, None, None) for b in bufs]
    for h in hdrs:
        _winmm.waveInPrepareHeader(hwi, ctypes.byref(h), ctypes.sizeof(_WAVEHDR))
        _winmm.waveInAddBuffer(hwi, ctypes.byref(h), ctypes.sizeof(_WAVEHDR))
    if _winmm.waveInStart(hwi) != 0:
        for h in hdrs:
            _winmm.waveInUnprepareHeader(hwi, ctypes.byref(h), ctypes.sizeof(_WAVEHDR))
        _winmm.waveInClose(hwi)
        return None, None, None
    return hwi, bufs, hdrs


def _close_winmm_stream(hwi, hdrs):
    if not hwi:
        return
    try:
        _winmm.waveInStop(hwi)
        _winmm.waveInReset(hwi)
        for h in hdrs:
            _winmm.waveInUnprepareHeader(hwi, ctypes.byref(h), ctypes.sizeof(_WAVEHDR))
        _winmm.waveInClose(hwi)
    except Exception:
        pass


def _save_norm_wav(wav_path, chunks):
    arr = np.concatenate(chunks, axis=0).astype(np.float32)
    peak = float(np.max(np.abs(arr))) if arr.size else 0.0
    if 600.0 < peak < 14000.0:
        gain = min(3.5, 14000.0 / peak)
        arr = np.clip(arr * gain, -32767.0, 32767.0)
    wav_write(wav_path, 44100, arr.astype(np.int16))


def _record_winmm_ptt(out_wav, orb, max_secs=20.0, from_wake=False):
    out_wav = os.path.abspath(out_wav)
    _wake_abort.set()
    try:
        with _MIC_LOCK:
            hwi, bufs, hdrs = _open_winmm_stream()
            if hwi is not None:
                try:
                    chunks = []
                    idx = 0
                    t0 = time.time()
                    limit = min(float(max_secs), 7.5) if from_wake else float(max_secs)
                    spoke = False
                    quiet_cnt = 0
                    while not orb.stop_recording.is_set() and (time.time() - t0) < limit:
                        h = hdrs[idx]
                        if h.dwFlags & 1:
                            nb = h.dwBytesRecorded
                            if nb >= 2:
                                pcm = np.frombuffer(bufs[idx].raw[:nb], dtype=np.int16).copy()
                                chunks.append(pcm)
                                rms = float(np.sqrt(np.mean(pcm.astype(np.float32) ** 2)))
                                orb.mic_level = min(1.0, rms / 1800.0)
                                if from_wake and (time.time() - t0) > 0.35:
                                    if rms > 220.0:
                                        spoke = True
                                        quiet_cnt = 0
                                    elif spoke:
                                        quiet_cnt += 1
                                        if quiet_cnt >= 7:
                                            break
                            _winmm.waveInUnprepareHeader(hwi, ctypes.byref(h), ctypes.sizeof(_WAVEHDR))
                            h.dwFlags = 0
                            h.dwBytesRecorded = 0
                            _winmm.waveInPrepareHeader(hwi, ctypes.byref(h), ctypes.sizeof(_WAVEHDR))
                            _winmm.waveInAddBuffer(hwi, ctypes.byref(h), ctypes.sizeof(_WAVEHDR))
                            idx = (idx + 1) % len(hdrs)
                        else:
                            time.sleep(0.015)
                    if chunks:
                        _save_norm_wav(out_wav, chunks)
                        return os.path.exists(out_wav) and os.path.getsize(out_wav) > 2000
                    return False
                finally:
                    orb.mic_level = 0.0
                    _close_winmm_stream(hwi, hdrs)

            alias = f"clicky_ptt_{threading.get_ident()}"
            _winmm_cmd(f"close {alias}")
            if _winmm_cmd(f"open new type waveaudio alias {alias}")[0] != 0:
                return False
            _winmm_cmd(f"set {alias} time format ms bitspersample 16 channels 1 samplespersec 44100 bytespersec 88200 alignment 2")
            _winmm_cmd(f"record {alias}")
            t0 = time.time()
            limit = min(float(max_secs), 5.0) if from_wake else float(max_secs)
            while not orb.stop_recording.is_set() and (time.time() - t0) < limit:
                orb.mic_level = 0.04 + 0.03 * abs(math.sin((time.time() - t0) * 6.0))
                time.sleep(0.03)
            _winmm_cmd(f"stop {alias}")
            _winmm_cmd(f'save {alias} "{out_wav}"')
            _winmm_cmd(f"close {alias}")
            return os.path.exists(out_wav) and os.path.getsize(out_wav) > 2000
    finally:
        orb.mic_level = 0.0
        _wake_abort.clear()


def _log_wake(orb, msg):
    ts = time.strftime("%H:%M:%S")
    line = f"[{ts}] [WAKE] {msg}"
    try:
        open(os.path.join(BASE_DIR, "wake_debug.log"), "a", encoding="utf-8").write(line + "\n")
    except Exception:
        pass
    try:
        if hasattr(orb, "log_lines"):
            orb.log_lines.append(line)
    except Exception:
        pass


def _is_wake_hit(heard, bname):
    hl = heard.lower().strip(" ?!.,")
    b_low = (bname or "Clicky").strip().lower() or "clicky"
    if b_low in hl:
        return True
    if b_low == "clicky":
        if re.search(r"\b(clicky|klicky|cliky|clickie|cloaky)\b", hl):
            return True
        words = re.findall(r"[a-z']+", hl)
        for i, w in enumerate(words):
            if i > 0 and words[i - 1] in ("hey", "yo", "hi", "okay", "ok", "a", "the", "take"):
                if w in ("click", "clicks", "clicking", "clucky", "quickie", "sticky", "lydia") or difflib.SequenceMatcher(None, w, "clicky").ratio() >= 0.62:
                    return True
    return False


def _start_wake_word_daemon(orb):
    if getattr(orb, "_wake_started", False):
        return
    orb._wake_started = True
    wake_busy = threading.Lock()
    last_fire = [0.0]
    last_api_check = [0.0]

    def _process_utterance(utt_chunks, speech_rms):
        if not wake_busy.acquire(blocking=False):
            return
        tmp_w = os.path.abspath(os.path.join(BASE_DIR, f"wake_{int(time.time()*1000)}.wav"))
        try:
            _save_norm_wav(tmp_w, utt_chunks)
            raw_wav_rms = _wav_rms(tmp_w)
            if speech_rms <= 280.0 and raw_wav_rms <= 280.0:
                return
            gk = open(GROQ_KEY_FILE, "r", encoding="utf-8").read().strip() if os.path.exists(GROQ_KEY_FILE) else ""
            gmk = open(GEMINI_KEY_FILE, "r", encoding="utf-8").read().strip() if os.path.exists(GEMINI_KEY_FILE) else ""
            if not gk and not gmk:
                return
            heard = transcribe_groq(tmp_w, gk)
            if not heard:
                return
            _log_wake(orb, f"RMS={speech_rms:.1f} -> Heard={heard!r}")
            bname = str(getattr(orb, "bot_name", "Clicky")).strip() or "Clicky"
            b_low = bname.lower()
            if _is_wake_hit(heard, bname) and orb.state == "idle" and (time.time() - last_fire[0]) > 2.0:
                last_fire[0] = time.time()
                _log_wake(orb, "WAKE HIT! Activating Clicky!")
                play_clicky_sfx("listen", orb)
                hl = heard.lower().strip(" ?!.,")
                cmd_part = re.sub(
                    rf"^(?:hey|yo|hi|okay|ok|a|the|take)?[\s,]*\b(?:{re.escape(b_low)}|klicky|cliky|clickie|cloaky|clicking|click|clicks|lydia)\b[\s,!?.]*",
                    "", hl
                ).strip()
                if len(cmd_part) >= 3:
                    orb.signals.show_note.emit(f"You: {heard}")
                    orb.signals.state_changed.emit("thinking")
                    ans = orb._execute_command(cmd_part)
                    orb.signals.state_changed.emit("speaking")
                    orb.signals.show_note.emit(ans)
                    if orb.mod_flags.get("Neural TTS Replies", True):
                        speak_text(ans, getattr(orb, "voice_pref", "Kid (Ana Neural)"), getattr(orb, "voice_rate", 2))
                    orb.signals.state_changed.emit("idle")
                else:
                    orb.signals.wake_trigger.emit()
        except Exception as wex:
            _log_wake(orb, f"Wake worker error: {wex}")
            orb.signals.state_changed.emit("idle")
        finally:
            if os.path.exists(tmp_w):
                try:
                    os.remove(tmp_w)
                except Exception:
                    pass
            wake_busy.release()

    def _wake_loop():
        _log_wake(orb, f"WinMM Continuous Wake Daemon started (wake_enabled={getattr(orb, 'wake_enabled', True)})")
        while True:
            if not getattr(orb, "wake_enabled", True) or orb.state != "idle" or _wake_abort.is_set() or (not os.path.exists(GROQ_KEY_FILE) and not os.path.exists(GEMINI_KEY_FILE)):
                time.sleep(0.15)
                continue
            with _MIC_LOCK:
                if not getattr(orb, "wake_enabled", True) or orb.state != "idle" or _wake_abort.is_set():
                    continue
                hwi, bufs, hdrs = _open_winmm_stream()
                if hwi is None:
                    _log_wake(orb, "waveInOpen failed — retrying in 1.5s")
                    time.sleep(1.5)
                    continue
                try:
                    idx = 0
                    pre_roll = []
                    utt = []
                    in_speech = False
                    loud_streak = 0
                    quiet_streak = 0
                    noise_floor = 60.0
                    spoken_rms = []
                    while getattr(orb, "wake_enabled", True) and orb.state == "idle" and not _wake_abort.is_set():
                        h = hdrs[idx]
                        if h.dwFlags & 1:
                            nb = h.dwBytesRecorded
                            if nb >= 2:
                                pcm = np.frombuffer(bufs[idx].raw[:nb], dtype=np.int16).copy()
                                rms = float(np.sqrt(np.mean(pcm.astype(np.float32) ** 2)))
                                sens = int(getattr(orb, "mod_values", {}).get("Wake-Word Mic Sensitivity", 40))
                                min_rms = max(220.0, 280.0 + (40 - sens) * 3.5)
                                thresh = max(min_rms, min(700.0, noise_floor * 2.5))

                                if not in_speech:
                                    pre_roll.append(pcm)
                                    if len(pre_roll) > 8:
                                        pre_roll.pop(0)
                                    if rms > thresh:
                                        loud_streak += 1
                                        if loud_streak >= 2:
                                            in_speech = True
                                            utt = list(pre_roll) + [pcm]
                                            spoken_rms = [rms]
                                            quiet_streak = 0
                                    else:
                                        loud_streak = 0
                                        noise_floor = noise_floor * 0.96 + min(rms, 220.0) * 0.04
                                else:
                                    utt.append(pcm)
                                    if rms > thresh * 0.7:
                                        spoken_rms.append(rms)
                                        quiet_streak = 0
                                    else:
                                        quiet_streak += 1
                                    if quiet_streak >= 5 or len(utt) >= 34:
                                        snap = list(utt)
                                        avg_r = float(np.mean(spoken_rms)) if spoken_rms else 0.0
                                        in_speech = False
                                        loud_streak = 0
                                        quiet_streak = 0
                                        utt.clear()
                                        now_t = time.time()
                                        if avg_r > min_rms and (now_t - last_fire[0]) > 2.0 and (now_t - last_api_check[0]) > 2.0:
                                            last_api_check[0] = now_t
                                            threading.Thread(target=_process_utterance, args=(snap, avg_r), daemon=True).start()
                            _winmm.waveInUnprepareHeader(hwi, ctypes.byref(h), ctypes.sizeof(_WAVEHDR))
                            h.dwFlags = 0
                            h.dwBytesRecorded = 0
                            _winmm.waveInPrepareHeader(hwi, ctypes.byref(h), ctypes.sizeof(_WAVEHDR))
                            _winmm.waveInAddBuffer(hwi, ctypes.byref(h), ctypes.sizeof(_WAVEHDR))
                            idx = (idx + 1) % len(hdrs)
                        else:
                            time.sleep(0.015)
                finally:
                    _close_winmm_stream(hwi, hdrs)
            time.sleep(0.08)

    threading.Thread(target=_wake_loop, daemon=True).start()


# --- Canonical Groq LLM, Vision & Mini-App Generator ---
def _parse_json_reply(raw):
    s = str(raw).strip()
    s_clean = re.sub(r"^```(?:json)?\s*|```$", "", s, flags=re.I | re.M).strip()
    if "{" in s_clean and "}" in s_clean:
        try:
            j_str = s_clean[s_clean.find("{"):s_clean.rfind("}") + 1]
            obj = json.loads(j_str)
            rep = str(obj.get("reply") or obj.get("text") or obj.get("answer") or "Right here!").strip()
            nx = float(obj["x"]) if obj.get("x") is not None else None
            ny = float(obj["y"]) if obj.get("y") is not None else None
            return rep, nx, ny
        except Exception:
            pass
    m = re.search(r"POINT:\s*(\d+(?:\.\d+)?)\s*,\s*(\d+(?:\.\d+)?)", s_clean, re.I)
    if not m:
        m = re.search(r"\((\d{1,4})\s*,\s*(\d{1,4})\)", s_clean)
    nx = float(m.group(1)) if m else None
    ny = float(m.group(2)) if m else None
    clean = re.sub(r"POINT:.*$", "", s_clean, flags=re.I | re.S)
    clean = re.sub(r"\s*at\s*\(\d+\s*,\s*\d+\)\.?", ".", clean, flags=re.I).strip()
    return (clean or "Right here!"), nx, ny


def _groq_request(method, path, body, headers):
    global _GROQ_CONN
    with _GROQ_LOCK:
        for attempt in range(2):
            try:
                if _GROQ_CONN is None:
                    _GROQ_CONN = http.client.HTTPSConnection(API_GROQ, timeout=15)
                _GROQ_CONN.request(method, path, body=body, headers=headers)
                resp = _GROQ_CONN.getresponse()
                raw = resp.read()
                if resp.status >= 400:
                    raise urllib.error.HTTPError(
                        f"https://{API_GROQ}{path}", resp.status, resp.reason, resp.headers, io.BytesIO(raw)
                    )
                return json.loads(raw.decode("utf-8"))
            except urllib.error.HTTPError:
                raise
            except Exception:
                try:
                    if _GROQ_CONN:
                        _GROQ_CONN.close()
                except Exception:
                    pass
                _GROQ_CONN = None
                if attempt == 1:
                    raise


def _get_live_context():
    ctx_parts = [f"Time: {time.strftime('%I:%M %p, %A %b %d, %Y')}"]
    try:
        hwnd = ctypes.windll.user32.GetForegroundWindow()
        length = ctypes.windll.user32.GetWindowTextLengthW(hwnd)
        if length > 0:
            buf = ctypes.create_unicode_buffer(length + 1)
            ctypes.windll.user32.GetWindowTextW(hwnd, buf, length + 1)
            if buf.value.strip():
                ctx_parts.append(f"Active Window: {buf.value.strip()[:90]}")
    except Exception:
        pass
    clip_txt = _get_clipboard_text()
    if clip_txt and len(clip_txt) <= 400:
        ctx_parts.append(f"Clipboard: {clip_txt}")
    return " | ".join(ctx_parts)


def _remember_turn(user_msg, bot_reply):
    global _CHAT_HISTORY
    if not bot_reply:
        return
    _CHAT_HISTORY.append({"role": "user", "content": user_msg})
    _CHAT_HISTORY.append({"role": "assistant", "content": bot_reply})
    if len(_CHAT_HISTORY) > 12:
        _CHAT_HISTORY = _CHAT_HISTORY[-12:]


def _get_groq_models(gk):
    global _CACHED_GROQ_FAST, _CACHED_GROQ_SMART
    if _CACHED_GROQ_FAST and _CACHED_GROQ_SMART:
        return _CACHED_GROQ_FAST, _CACHED_GROQ_SMART
    try:
        req = urllib.request.Request(
            f"https://{API_GROQ}/openai/v1/models",
            headers={"Authorization": f"Bearer {gk}", "User-Agent": "Clicky/7.5"}
        )
        with urllib.request.urlopen(req, timeout=6) as r:
            ids = [m["id"] for m in json.loads(r.read().decode("utf-8")).get("data", [])]
        preferred_fast = ["llama-3.1-8b-instant", "openai/gpt-oss-20b"]
        preferred_smart = ["openai/gpt-oss-120b", "llama-3.3-70b-versatile"]
        _CACHED_GROQ_FAST = next((m for m in preferred_fast if m in ids), "llama-3.1-8b-instant")
        _CACHED_GROQ_SMART = next((m for m in preferred_smart if m in ids), "llama-3.3-70b-versatile")
    except Exception:
        _CACHED_GROQ_FAST = "llama-3.1-8b-instant"
        _CACHED_GROQ_SMART = "openai/gpt-oss-120b"
    return _CACHED_GROQ_FAST, _CACHED_GROQ_SMART


def ask_groq(prompt, gk, bot_name="Clicky"):
    if not gk:
        return "Add your free Groq API key in API Credentials first."
    p_low = prompt.lower().strip()
    is_deep = any(w in p_low for w in ("code", "python", "script", "html", "debug", "build a", "make a", "create a", "explain", "traceback"))
    fast_m, smart_m = _get_groq_models(gk)
    model_id = smart_m if is_deep else fast_m
    mem_str = " ".join(load_memory())
    sys_msg = (
        f"You are {bot_name}, a Windows AI desktop companion created by Zerkz ({mem_str}) that CAN directly control Windows. "
        f"Live Context: [{_get_live_context()}]. "
        "If the user asks you to perform a local Windows action (like emptying recycle bin, clearing temp files, locking PC, muting, etc.), "
        "reply ONLY with: RUN_PS: <single safe powershell command>. "
        "Otherwise give a concise, high-IQ 1-3 sentence answer with no markdown or emojis."
    )
    messages = [{"role": "system", "content": sys_msg}]
    messages.extend(_CHAT_HISTORY[-8:])
    messages.append({"role": "user", "content": prompt})

    headers = {
        "Authorization": f"Bearer {gk}",
        "Content-Type": "application/json",
        "User-Agent": "Clicky/7.5",
        "Connection": "keep-alive"
    }
    for mid in (model_id, "llama-3.3-70b-versatile", "llama-3.1-8b-instant"):
        body = {
            "model": mid,
            "messages": messages,
            "max_tokens": 350,
            "temperature": 0.35
        }
        if mid == "openai/gpt-oss-120b":
            body["reasoning_effort"] = "low"
        try:
            data = _groq_request("POST", "/openai/v1/chat/completions", json.dumps(body).encode("utf-8"), headers)
            ans = data["choices"][0]["message"]["content"].strip()
            if ans.startswith("RUN_PS:"):
                ps_cmd = ans.replace("RUN_PS:", "", 1).strip()
                subprocess.run(["powershell", "-NoProfile", "-WindowStyle", "Hidden", "-Command", ps_cmd], creationflags=0x08000000)
                return "Done! Executed that on your PC."
            _remember_turn(prompt, ans)
            return ans
        except urllib.error.HTTPError as he:
            if he.code in (404, 429, 400):
                continue
            return f"API {he.code}: {he.reason}"
        except Exception as ex:
            return f"API error: {ex}"
    return "API error: no available models responded."


def generate_ai_widget(spoken, gk, orb=None):
    if not gk:
        if orb:
            orb.signals.show_note.emit("Add your Groq API key first to build mini-apps!")
        return
    try:
        _, smart_m = _get_groq_models(gk)
        body = {
            "model": smart_m,
            "messages": [
                {
                    "role": "system",
                    "content": (
                        "You generate complete, self-contained single-file HTML5 + CSS + JavaScript interactive apps/games. "
                        "Use sleek dark neon styling (#07080f background, #7c5cff accent). "
                        "Output ONLY raw HTML starting with <!DOCTYPE html> and ending with </html>. No markdown fences or prose."
                    )
                },
                {"role": "user", "content": spoken}
            ],
            "max_tokens": 2400,
            "temperature": 0.4
        }
        if smart_m == "openai/gpt-oss-120b":
            body["reasoning_effort"] = "low"
        req = urllib.request.Request(
            f"https://{API_GROQ}/openai/v1/chat/completions",
            data=json.dumps(body).encode("utf-8"),
            headers={"Authorization": f"Bearer {gk}", "Content-Type": "application/json", "User-Agent": "Clicky/7.5"}
        )
        with urllib.request.urlopen(req, timeout=28) as r:
            raw_html = json.loads(r.read().decode("utf-8"))["choices"][0]["message"]["content"].strip()
        clean_html = re.sub(r"^```(?:html)?\s*|```$", "", raw_html, flags=re.I | re.M).strip()
        if "<html" not in clean_html.lower():
            clean_html = f"<!DOCTYPE html><html><body style='background:#07080f;color:#f8fafc;font-family:sans-serif;padding:24px;'>{clean_html}</body></html>"
        out_path = os.path.join(WIDGETS_DIR, f"clicky_app_{int(time.time())}.html")
        open(out_path, "w", encoding="utf-8").write(clean_html)
        os.startfile(out_path)
        if orb:
            orb.signals.show_note.emit(f"Mini-app launched! Saved to {os.path.basename(out_path)}")
    except Exception as ex:
        if orb:
            orb.signals.show_note.emit(f"Mini-app error: {ex}")


def capture_screen_b64(zoom_cursor=False, quality=88):
    try:
        cur = QCursor.pos()
        scr = QGuiApplication.screenAt(cur) or QGuiApplication.primaryScreen()
        geo = scr.geometry()
        pix = scr.grabWindow(0)
        if zoom_cursor:
            dpr = pix.devicePixelRatio() or 1.0
            cx = int((cur.x() - geo.x()) * dpr)
            cy = int((cur.y() - geo.y()) * dpr)
            zw, zh = int(pix.width() * 0.35), int(pix.height() * 0.35)
            zx = max(0, min(pix.width() - zw, cx - zw // 2))
            zy = max(0, min(pix.height() - zh, cy - zh // 2))
            pix = pix.copy(zx, zy, zw, zh)
            vx, vy = geo.x() + int(zx / dpr), geo.y() + int(zy / dpr)
            sw, sh = int(zw / dpr), int(zh / dpr)
        else:
            vx, vy, sw, sh = geo.x(), geo.y(), geo.width(), geo.height()

        img = pix.toImage().convertToFormat(QImage.Format.Format_RGB888)
        p = QPainter(img)
        p.setPen(QPen(QColor(255, 255, 0, 115), 1))
        w, h = img.width(), img.height()
        for step in range(100, 1000, 100):
            gx = int((step / 1000.0) * w)
            gy = int((step / 1000.0) * h)
            p.drawLine(gx, 0, gx, h)
            p.drawLine(0, gy, w, gy)
            p.drawText(gx + 3, 14, str(step))
            p.drawText(4, gy - 3, str(step))
        p.end()

        buf = QBuffer()
        buf.open(QIODevice.OpenModeFlag.WriteOnly)
        img.save(buf, "JPEG", max(40, min(100, int(quality))))
        return base64.b64encode(bytes(buf.data())).decode("ascii"), vx, vy, sw, sh
    except Exception:
        return None, 0, 0, 1920, 1080


def ask_vision_smart(prompt, img_b64, groq_key, gemini_key="", bot_name="Clicky"):
    if not img_b64:
        return ask_groq(prompt, groq_key, bot_name=bot_name), None, None

    mem_str = " ".join(load_memory())
    sys_prompt = (
        f"You are {bot_name}, a hyper-intelligent desktop AI companion ({mem_str}) looking at a sharp screenshot of the user's monitor. "
        "Read all visible text, numbers, chat logs, menus, icons, and UI details carefully and accurately. "
        "Return ONLY valid JSON with keys: "
        '"reply" (1-2 crisp, direct, accurate spoken sentences with no markdown or emojis) and '
        '"x" and "y" (integers 0 to 1000 representing the exact center of the matching button, tab, icon, or UI element on screen where x=0 is left, x=1000 is right, y=0 is top, y=1000 is bottom; CRITICAL: if the user asks where something is, asks you to point, or asks what to click, you MUST provide non-null integer x and y for the best matching spot on screen).'
    )

    if gemini_key:
        payload = {
            "contents": [{
                "parts": [
                    {"text": f"{sys_prompt}\nUser question: {prompt} [{_get_live_context()}]"},
                    {"inline_data": {"mime_type": "image/jpeg", "data": img_b64}}
                ]
            }],
            "generationConfig": {"temperature": 0.2, "maxOutputTokens": 320}
        }
        for g_model in ("gemini-2.5-flash", "gemini-flash-latest", "gemini-3.5-flash-lite", "gemini-flash-lite-latest"):
            try:
                url = f"https://{GEN_GOOGLE}/v1beta/models/{g_model}:generateContent?key={gemini_key}"
                req = urllib.request.Request(
                    url,
                    data=json.dumps(payload).encode("utf-8"),
                    headers={"User-Agent": "Mozilla/5.0", "Content-Type": "application/json"}
                )
                with urllib.request.urlopen(req, timeout=20) as r:
                    data = json.loads(r.read().decode("utf-8"))
                    raw = data["candidates"][0]["content"]["parts"][0]["text"].strip()
                    rep, rx, ry = _parse_json_reply(raw)
                    if rep:
                        _remember_turn(prompt, rep)
                        return rep, rx, ry
            except Exception:
                continue

    if groq_key:
        headers = {
            "User-Agent": "Mozilla/5.0",
            "Authorization": f"Bearer {groq_key}",
            "Content-Type": "application/json",
            "Connection": "keep-alive"
        }
        for v_model in ("qwen/qwen3.8-27b", "meta-llama/llama-4-maverick-17b-128e-instruct"):
            try:
                payload = {
                    "model": v_model,
                    "messages": [
                        {"role": "system", "content": sys_prompt},
                        {
                            "role": "user",
                            "content": [
                                {"type": "text", "text": f"{prompt} [{_get_live_context()}]"},
                                {"type": "image_url", "image_url": {"url": f"data:image/jpeg;base64,{img_b64}"}}
                            ]
                        }
                    ],
                    "max_tokens": 300
                }
                if "qwen" in v_model:
                    payload["reasoning_effort"] = "none"
                data = _groq_request("POST", "/openai/v1/chat/completions", json.dumps(payload).encode("utf-8"), headers)
                raw = data["choices"][0]["message"]["content"].strip()
                rep, rx, ry = _parse_json_reply(raw)
                if rep:
                    _remember_turn(prompt, rep)
                    return rep, rx, ry
            except urllib.error.HTTPError as e:
                if e.code in (404, 429, 400):
                    continue
                break
            except Exception:
                continue

    return ask_groq(prompt, groq_key, bot_name=bot_name), None, None


# --- 64-bit Win32 SysListView32 Desktop Icon Locator ---
def _get_desktop_listview_hwnd():
    u = ctypes.windll.user32
    u.FindWindowW.argtypes = [ctypes.c_wchar_p, ctypes.c_wchar_p]
    u.FindWindowW.restype = ctypes.c_void_p
    u.FindWindowExW.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_wchar_p, ctypes.c_wchar_p]
    u.FindWindowExW.restype = ctypes.c_void_p

    progman = u.FindWindowW("Progman", None)
    def_view = u.FindWindowExW(progman, None, "SHELLDLL_DefView", None) if progman else None
    if not def_view:
        found = []

        @ctypes.WINFUNCTYPE(ctypes.c_bool, ctypes.c_void_p, ctypes.c_void_p)
        def _enum_cb(hwnd, lparam):
            dv = u.FindWindowExW(hwnd, None, "SHELLDLL_DefView", None)
            if dv:
                found.append(dv)
                return False
            return True

        u.EnumWindows(_enum_cb, 0)
        if found:
            def_view = found[0]
    if def_view:
        lv = u.FindWindowExW(def_view, None, "SysListView32", "FolderView")
        if not lv:
            lv = u.FindWindowExW(def_view, None, "SysListView32", None)
        return lv
    return None


def _get_all_win32_desktop_icons():
    icons = []
    try:
        lv = _get_desktop_listview_hwnd()
        if not lv:
            return icons
        u = ctypes.windll.user32
        k32 = ctypes.windll.kernel32
        u.GetWindowThreadProcessId.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_ulong)]
        u.SendMessageW.argtypes = [ctypes.c_void_p, ctypes.c_uint, ctypes.c_size_t, ctypes.c_void_p]
        u.SendMessageW.restype = ctypes.c_ssize_t
        u.ClientToScreen.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
        u.ClientToScreen.restype = ctypes.c_bool
        k32.OpenProcess.argtypes = [ctypes.c_uint, ctypes.c_bool, ctypes.c_uint]
        k32.OpenProcess.restype = ctypes.c_void_p
        k32.VirtualAllocEx.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_size_t, ctypes.c_uint, ctypes.c_uint]
        k32.VirtualAllocEx.restype = ctypes.c_void_p
        k32.WriteProcessMemory.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_size_t, ctypes.c_void_p]
        k32.ReadProcessMemory.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_size_t, ctypes.c_void_p]
        k32.VirtualFreeEx.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_size_t, ctypes.c_uint]
        k32.CloseHandle.argtypes = [ctypes.c_void_p]

        class LVITEMW(ctypes.Structure):
            _fields_ = [
                ("mask", ctypes.c_uint), ("iItem", ctypes.c_int), ("iSubItem", ctypes.c_int),
                ("state", ctypes.c_uint), ("stateMask", ctypes.c_uint),
                ("pszText", ctypes.c_void_p), ("cchTextMax", ctypes.c_int),
                ("iImage", ctypes.c_int), ("lParam", ctypes.c_void_p),
                ("iIndent", ctypes.c_int), ("iGroupId", ctypes.c_int), ("cColumns", ctypes.c_uint),
                ("puColumns", ctypes.c_void_p), ("piColFmt", ctypes.c_void_p), ("iGroup", ctypes.c_int)
            ]

        class RECT(ctypes.Structure):
            _fields_ = [("left", ctypes.c_long), ("top", ctypes.c_long), ("right", ctypes.c_long), ("bottom", ctypes.c_long)]

        class POINT(ctypes.Structure):
            _fields_ = [("x", ctypes.c_long), ("y", ctypes.c_long)]

        pid = ctypes.c_ulong()
        u.GetWindowThreadProcessId(lv, ctypes.byref(pid))
        hproc = k32.OpenProcess(0x0010 | 0x0020 | 0x0008, False, pid.value)
        if not hproc:
            return icons

        try:
            count = int(u.SendMessageW(lv, 0x1004, 0, None))
            if count <= 0 or count > 300:
                return icons
            mem_rect = k32.VirtualAllocEx(hproc, None, ctypes.sizeof(RECT), 0x3000, 0x04)
            mem_item = k32.VirtualAllocEx(hproc, None, ctypes.sizeof(LVITEMW), 0x3000, 0x04)
            mem_txt = k32.VirtualAllocEx(hproc, None, 520, 0x3000, 0x04)
            if not mem_rect or not mem_item or not mem_txt:
                return icons
            try:
                scr = QGuiApplication.primaryScreen()
                geo = scr.geometry() if scr else None
                try:
                    u.GetDpiForWindow.argtypes = [ctypes.c_void_p]
                    dpi_scale = (u.GetDpiForWindow(lv) or 96) / 96.0
                except Exception:
                    dpi_scale = scr.devicePixelRatio() if scr else 1.0
                sw = float(geo.width()) if geo else 1920.0
                sh = float(geo.height()) if geo else 1080.0

                for i in range(count):
                    lvi = LVITEMW()
                    lvi.mask = 0x0001
                    lvi.iItem = i
                    lvi.pszText = mem_txt
                    lvi.cchTextMax = 250
                    k32.WriteProcessMemory(hproc, mem_item, ctypes.byref(lvi), ctypes.sizeof(lvi), None)
                    u.SendMessageW(lv, 0x1073, i, mem_item)
                    txt_buf = ctypes.create_unicode_buffer(250)
                    k32.ReadProcessMemory(hproc, mem_txt, ctypes.byref(txt_buf), 500, None)
                    name = (txt_buf.value or "").strip()
                    if not name:
                        continue

                    rc = RECT(1, 0, 0, 0)
                    k32.WriteProcessMemory(hproc, mem_rect, ctypes.byref(rc), ctypes.sizeof(rc), None)
                    u.SendMessageW(lv, 0x100E, i, mem_rect)
                    k32.ReadProcessMemory(hproc, mem_rect, ctypes.byref(rc), ctypes.sizeof(rc), None)

                    pt = POINT(int((rc.left + rc.right) // 2), int((rc.top + rc.bottom) // 2))
                    u.ClientToScreen(lv, ctypes.byref(pt))
                    lx = int(pt.x / dpi_scale)
                    ly = int(pt.y / dpi_scale)
                    nx = int(max(0, min(1000, (lx / sw) * 1000.0)))
                    ny = int(max(0, min(1000, (ly / sh) * 1000.0)))
                    icons.append((name, lx, ly, nx, ny))
            finally:
                if mem_rect:
                    k32.VirtualFreeEx(hproc, mem_rect, 0, 0x8000)
                if mem_item:
                    k32.VirtualFreeEx(hproc, mem_item, 0, 0x8000)
                if mem_txt:
                    k32.VirtualFreeEx(hproc, mem_txt, 0, 0x8000)
        finally:
            k32.CloseHandle(hproc)
    except Exception:
        pass
    return icons


def find_exact_screen_target(spoken, min_ratio=0.68):
    q = re.sub(
        r"^(hey\s+|yo\s+)?(clicky[\s,]+)?(can\s+you\s+|could\s+you\s+|please\s+)*"
        r"(where\s+is\s+|where's\s+|wheres\s+|find\s+|point\s+to\s+|show\s+me\s+|locate\s+)(the\s+|my\s+)?",
        "", spoken.lower().strip(" ?!.")
    )
    q = re.sub(r"\s+(icon|shortcut|app|button|on\s+my\s+screen|on\s+desktop)$", "", q).strip()
    if not q or len(q) < 2:
        return None
    best_score = 0.0
    best_hit = None
    for name, lx, ly, nx, ny in _get_all_win32_desktop_icons():
        nl = name.lower()
        score = difflib.SequenceMatcher(None, q, nl).ratio()
        if q == nl:
            score += 1.0
        elif q in nl or nl in q:
            score += 0.45
        if score >= min_ratio and score > best_score:
            best_score = score
            best_hit = (lx, ly, name)
    return best_hit


# --- Signals & Primary Floating Orb ---
class Signals(QObject):
    state_changed = pyqtSignal(str)
    show_note = pyqtSignal(str)
    console_reply = pyqtSignal(str)
    open_chess = pyqtSignal()
    wake_trigger = pyqtSignal()
    toggle_laser = pyqtSignal()
    toggle_hud = pyqtSignal(bool)
    launch_bounce = pyqtSignal()
    point_target = pyqtSignal(int, int)


class ClickyOrb(QWidget):
    def __init__(self):
        super().__init__()
        self.setWindowFlags(Qt.WindowType.FramelessWindowHint | Qt.WindowType.WindowStaysOnTopHint | Qt.WindowType.Tool)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground)
        self.resize(64, 64)

        cpos = QCursor.pos()
        self.cur_x = float(cpos.x() + 26)
        self.cur_y = float(cpos.y() + 26)
        self.move(int(self.cur_x), int(self.cur_y))

        self.state = "idle"
        self.phase = 0.0
        self.follow_cursor = True
        self.drag_pos = None
        self.see_screen = True
        self.voice_pref = "Kid (Ana Neural)"
        self.voice_rate = 2
        self.bot_name = "Clicky"
        self.wake_enabled = True
        self.stop_recording = threading.Event()
        self.target_pt = None
        self.last_pointed_pt = None
        self.target_until = 0.0
        self._bouncing = False
        self._dragging = False
        self._bounce_cooldown_until = 0.0
        self.log_lines = []

        self.signals = Signals()
        self.signals.state_changed.connect(self.set_state)
        self.signals.show_note.connect(self.popup_note)
        self.signals.point_target.connect(self.set_point_target)

        self.anim = QTimer(self)
        self.anim.timeout.connect(self._tick)
        self.anim.start(25)

        QTimer.singleShot(300, lambda: self.popup_note("Clicky ready! Press \\ or say 'Hey Clicky'."))

    def set_point_target(self, tx, ty):
        self.target_pt = (tx, ty)
        self.last_pointed_pt = (tx, ty)
        hold = float(getattr(self, "mod_values", {}).get("Point-to-Click Arrows", 8))
        self.target_until = time.time() + max(2.0, hold)

    def _tick(self):
        self.phase += 0.14
        now = time.time()
        if getattr(self, "_bouncing", False) or getattr(self, "_dragging", False) or now < getattr(self, "_bounce_cooldown_until", 0.0):
            self.update()
            return
        if self.target_pt and now < self.target_until and self.drag_pos is None:
            tx, ty = self.target_pt
            if tx < 110:
                goal_x = float(tx - 6)
                goal_y = max(0.0, float(ty - 56))
            else:
                goal_x = max(0.0, float(tx - 58))
                goal_y = max(0.0, float(ty - 58))
            self.cur_x += (goal_x - self.cur_x) * 0.25
            self.cur_y += (goal_y - self.cur_y) * 0.25
            self.move(int(self.cur_x), int(self.cur_y))
        else:
            self.target_pt = None
            if self.follow_cursor and self.drag_pos is None:
                cpos = QCursor.pos()
                lerp = max(0.05, min(0.50, float(getattr(self, "mod_values", {}).get("Cursor Follow Orb", 18)) / 100.0))
                tx = cpos.x() + 24.0
                ty = cpos.y() + 24.0 + math.sin(self.phase * 0.7) * 3.0
                self.cur_x += (tx - self.cur_x) * lerp
                self.cur_y += (ty - self.cur_y) * lerp
                self.move(int(self.cur_x), int(self.cur_y))
        self.update()

    def set_state(self, st):
        self.state = st
        self.update()

    def popup_note(self, msg):
        QToolTip.showText(self.mapToGlobal(self.rect().bottomRight()), msg, self, self.rect(), 5500)

    def mousePressEvent(self, e):
        if e.button() == Qt.MouseButton.LeftButton:
            self.target_pt = None
            self.drag_pos = e.globalPosition().toPoint() - self.frameGeometry().topLeft()
        elif e.button() == Qt.MouseButton.RightButton and (e.modifiers() & Qt.KeyboardModifier.ControlModifier):
            self.open_menu(e.globalPosition().toPoint())

    def mouseMoveEvent(self, e):
        if self.drag_pos and (e.buttons() & Qt.MouseButton.LeftButton):
            pos = e.globalPosition().toPoint() - self.drag_pos
            self.cur_x, self.cur_y = float(pos.x()), float(pos.y())
            self.move(pos)

    def mouseReleaseEvent(self, e):
        self.drag_pos = None

    def open_menu(self, pos):
        m = QMenu(self)
        fol_act = m.addAction(f"{'Stop Following' if self.follow_cursor else 'Follow'} Cursor")
        vis_act = m.addAction(f"{'Disable' if self.see_screen else 'Enable'} Screen Vision")
        bnc_act = m.addAction("Bounce Orb!")
        set_act = m.addAction("Open Clicky Studio")
        c_act = m.addAction("Close Clicky")

        chosen = m.exec(pos)
        if chosen == fol_act:
            self.follow_cursor = not self.follow_cursor
        elif chosen == vis_act:
            self.see_screen = not self.see_screen
            self.popup_note(f"Screen Vision: {'ON' if self.see_screen else 'OFF'}")
        elif chosen == bnc_act and hasattr(self, "launch_bounce"):
            self.launch_bounce()
        elif chosen == set_act and hasattr(self, "open_settings_panel"):
            self.open_settings_panel()
        elif chosen == c_act:
            QApplication.quit()

    def start_listening(self, from_wake=False):
        pass


# === CLICKY 278 TUNABLE MODULES CATALOG ===
_RAW_BASE_100 = [
    ("Push-to-Talk Voice", "Record voice commands via global hotkey.", "Voice", True, "Max Secs", 20, "Press hotkey once to record and again to send."),
    ("Neural TTS Replies", "Speak answers aloud via Neural/SAPI voices.", "Voice", True, "Pitch Bias", 0, "Disable for silent text-only tooltip replies."),
    ("Context Auto-Correct", "Silently repair speech-to-text typos using context.", "Voice", True, "Strictness", 80, "Fixes gaming terms and app names automatically."),
    ("Multi-Turn Dialogue", "Retain recent conversation turns for follow-ups.", "Voice", True, "Turns Kept", 8, "Allows natural follow-up questions."),
    ("Whisper Noise Gate", "Filter background mic hum before transcription.", "Voice", True, "Threshold", 25, "Reduces false triggers from keyboard clicks."),
    ("Fast Speech Cadence", "Accelerate spoken feedback for rapid workflows.", "Voice", True, "Speed Boost", 2, "Adjusts spoken words per minute."),
    ("Whisper Turbo STT", "Use low-latency Whisper v3 Turbo transcription.", "Voice", True, "Beam Size", 5, "Fastest speech-to-text recognition mode."),
    ("Custom Vocab Boost", "Prioritize gaming and developer terms in STT.", "Voice", True, "Weight", 90, "Improves accuracy on Minecraft, Steam, and apps."),
    ("Voice Echo Guard", "Pause mic capture while Clicky is speaking.", "Voice", True, "Guard ms", 150, "Prevents Clicky from hearing its own voice."),
    ("Quick Dictation Mode", "Extend recording timeout for long paragraphs.", "Voice", False, "Max Secs", 45, "Useful when dictating long messages."),
    ("High-DPI Screen Vision", "Capture crisp monitor frames to read active apps.", "Vision", True, "JPEG Qual", 90, "Ask 'What is on my screen?' anytime."),
    ("Point-to-Click Arrows", "Glide to matching UI controls and point an arrow.", "Vision", True, "Hold Secs", 8, "Say 'Where is Steam?' to point directly at it."),
    ("2x Cursor Magnifier", "Upscale region around pointer for tiny text.", "Vision", True, "Zoom Factor", 2, "Say 'Zoom in and read this' over small text."),
    ("Desktop Icon Locator", "Locate desktop shortcuts natively at zero latency.", "Vision", True, "Match %", 68, "Finds desktop icons without cloud API calls."),
    ("UI Accessibility Tree", "Inspect foreground window buttons via Windows UI.", "Vision", True, "Scan Depth", 10, "Pinpoints exact button centers in apps."),
    ("Multi-Monitor Capture", "Automatically target whichever monitor holds cursor.", "Vision", True, "Auto-Detect", 1, "Supports dual and triple monitor setups."),
    ("Error Log Reader", "Read and explain on-screen crash or console errors.", "Vision", True, "Detail Lvl", 3, "Ask 'Why did this crash?' on any error popup."),
    ("Code & Terminal OCR", "Extract commands and code snippets from screen.", "Vision", True, "Sharpness", 95, "Reads terminal output and IDE panes."),
    ("Color & Pixel Inspector", "Identify hex colors visible near your cursor.", "Vision", True, "Sample px", 3, "Ask 'What color is under my cursor?'."),
    ("Menu & Tab Finder", "Locate browser tabs and ribbon menus visually.", "Vision", True, "Confidence", 75, "Finds specific open tabs or settings menus."),
    ("Cursor Follow Orb", "Glide smoothly beside your mouse pointer.", "Automation", True, "Lerp Speed", 18, "Disable to pin Clicky in one spot."),
    ("Smart App Launcher", "Open installed desktop apps or shortcuts by voice.", "Automation", True, "Match %", 65, "Say 'Open Steam' or 'Launch Discord'."),
    ("Process & Window Closer", "Close active windows or processes cleanly by name.", "Automation", True, "Force Flag", 1, "Say 'Close Epic Games' or 'Close this window'."),
    ("Voice Auto-Typer", "Inject Unicode keystrokes into active text boxes.", "Automation", True, "Key Delay", 8, "Say 'Type gg well played' into any chat."),
    ("Remote Click Executor", "Left-click the exact spot Clicky is pointing at.", "Automation", True, "Click ms", 30, "Say 'Click it' after Clicky points."),
    ("Double-Click Action", "Send rapid double-click at pointed coordinates.", "Automation", True, "Gap ms", 40, "Opens desktop icons and folders hands-free."),
    ("Right-Click Context", "Open right-click context menu at pointed target.", "Automation", True, "Hold ms", 20, "Triggers context menus at target spot."),
    ("Clipboard Auto-Paste", "Paste clipboard contents on voice command.", "Automation", True, "Delay ms", 50, "Say 'Paste that' into any active window."),
    ("Active Tab Switcher", "Cycle browser or app tabs via Ctrl+Tab macro.", "Automation", True, "Step Count", 1, "Say 'Next tab' to switch tabs hands-free."),
    ("Window Minimize & Max", "Minimize or maximize the active foreground window.", "Automation", True, "Anim ms", 50, "Say 'Minimize window' or 'Maximize window'."),
    ("Google Web Search", "Open instant Google search results in your browser.", "Web", True, "SafeSearch", 1, "Say 'Search for Minecraft potion recipes'."),
    ("YouTube Direct Search", "Search YouTube videos or music directly by voice.", "Web", True, "Auto-Open", 1, "Say 'Search YouTube for lo-fi beats'."),
    ("Wikipedia Quick Lookup", "Fetch concise encyclopedia facts on any topic.", "Web", True, "Sentences", 2, "Ask 'Who invented the transistor?'."),
    ("GitHub Repo Search", "Search open-source repositories on GitHub.", "Web", True, "Sort Stars", 1, "Say 'Search GitHub for PyQt6 themes'."),
    ("Reddit Thread Search", "Find community discussions and fixes on Reddit.", "Web", True, "Filter Top", 1, "Say 'Search Reddit for FPS boost'."),
    ("Weather Forecast Check", "Check local weather and temperature conditions.", "Web", True, "Units F/C", 1, "Ask 'What is the weather outside?'."),
    ("URL Quick Opener", "Launch any spoken website domain immediately.", "Web", True, "HTTPS Force", 1, "Say 'Go to groq.com' or 'Open youtube.com'."),
    ("Page Summary Mode", "Summarize long articles visible on your screen.", "Web", True, "Bullet Max", 3, "Ask 'Summarize this article'."),
    ("Fact Verification", "Cross-check quick claims with concise answers.", "Web", True, "Strictness", 85, "Ask 'Is that true?' about on-screen text."),
    ("Live News Briefing", "Get a fast spoken headline overview.", "Web", True, "Headlines", 3, "Ask 'Give me a quick tech news update'."),
    ("Borderless Game Overlay", "Keep Clicky visible above borderless games.", "Gaming", True, "Topmost Z", 1, "Works over Minecraft, Steam, and launchers."),
    ("Silent Text-Only HUD", "Show tooltip answers without interrupting game audio.", "Gaming", False, "HUD Secs", 6, "Great when in Discord voice calls."),
    ("Keybind Macro Sender", "Send Enter, Escape, or Tab keys by voice.", "Gaming", True, "Hold ms", 25, "Say 'Press Enter' or 'Press Escape'."),
    ("Minecraft Command Helper", "Generate exact Minecraft commands and crafting tips.", "Gaming", True, "Version", 21, "Ask 'How do I craft a comparator?'."),
    ("Steam Library Launcher", "Instant shortcut hooks for Steam and game clients.", "Gaming", True, "Fast Boot", 1, "Say 'Open Steam' from anywhere."),
    ("Low-Latency Turbo Brain", "Use ultra-fast 120B/70B inference for zero lag.", "Gaming", True, "Max Tokens", 240, "Minimizes pause time during gameplay."),
    ("Co-op Callout Typer", "Quickly type team callouts into in-game chat.", "Gaming", True, "Speed ms", 5, "Say 'Type on my way' during matches."),
    ("Game Wiki Lookup", "Answer item stats, boss drops, and quest steps.", "Gaming", True, "Concise", 1, "Ask game questions without alt-tabbing."),
    ("Discord Quick Focus", "Launch or focus Discord with one voice command.", "Gaming", True, "Priority", 1, "Say 'Open Discord' anytime."),
    ("Anti-Distraction Lock", "Keep Clicky pinned away from center crosshair.", "Gaming", False, "Margin px", 40, "Prevents cursor orb from entering aim zone."),
    ("Clipboard Summarizer", "Read and summarize text copied to your clipboard.", "Productivity", True, "Max Chars", 400, "Copy any text and ask 'Summarize what I copied'."),
    ("Quick Math Solver", "Solve arithmetic, algebra, and percentages aloud.", "Productivity", True, "Decimals", 2, "Ask 'What is 18 percent of 340?'."),
    ("Unit & Currency Convert", "Convert lengths, weights, temps, and currencies.", "Productivity", True, "Precision", 2, "Ask 'Convert 72 Fahrenheit to Celsius'."),
    ("Timer & Alert Helper", "Set quick spoken countdown reminders in background.", "Productivity", True, "Alert Secs", 5, "Say 'Set a timer for 5 minutes'."),
    ("Note & Idea Capture", "Save quick voice notes straight into Memory Vault.", "Productivity", True, "Auto-Tag", 1, "Say 'Remember to push my update tonight'."),
    ("Grammar & Tone Polish", "Rewrite copied text to sound cleaner or more formal.", "Productivity", True, "Style Lvl", 2, "Copy a draft and ask 'Make this sound professional'."),
    ("Message & Email Drafter", "Compose concise replies or announcements fast.", "Productivity", True, "Sentences", 3, "Ask 'Write a short Discord server announcement'."),
    ("Daily Schedule & Clock", "Report current time, day, and date immediately.", "Productivity", True, "24h Clock", 0, "Ask 'What time and day is it?'."),
    ("Folder & File Opener", "Open Desktop, Downloads, or Documents by voice.", "Productivity", True, "Fast Path", 1, "Say 'Open Downloads' or 'Open Desktop'."),
    ("Quick Text Translator", "Translate copied or spoken phrases across languages.", "Productivity", True, "Target Lang", 1, "Ask 'How do you say good luck in Japanese?'."),
    ("Master Volume Up", "Increase Windows system volume in clean steps.", "Media", True, "Step Count", 5, "Say 'Volume up' or 'Turn it up'."),
    ("Master Volume Down", "Decrease Windows system volume smoothly.", "Media", True, "Step Count", 5, "Say 'Volume down' or 'Turn it down'."),
    ("Instant Audio Mute", "Toggle Windows master audio mute immediately.", "Media", True, "Fade ms", 0, "Say 'Mute' or 'Unmute'."),
    ("Play / Pause Media", "Toggle playback for Spotify, YouTube, or players.", "Media", True, "Key Delay", 20, "Say 'Pause music' or 'Play'."),
    ("Next Track Skip", "Skip forward to the next song or video.", "Media", True, "Tap Count", 1, "Say 'Next song' or 'Skip track'."),
    ("Previous Track Back", "Restart or jump back to the previous track.", "Media", True, "Double Tap", 1, "Say 'Previous song'."),
    ("Spotify Quick Launch", "Open or focus Spotify desktop player on demand.", "Media", True, "Auto-Focus", 1, "Say 'Open Spotify'."),
    ("Audio Device Guard", "Keep mic stream resilient across headset switches.", "Media", True, "Sample kHz", 44, "Uses native WinMM 44.1kHz PCM capture."),
    ("Podcast Speed Hint", "Quick controls for media playback workflows.", "Media", True, "Step %", 10, "Works with browser and desktop media players."),
    ("Quiet Hours Auto-Mute", "Automatically silence TTS speech during set hours.", "Media", False, "Start Hour", 23, "Switches to silent tooltips late at night."),
    ("Desktop Screenshotter", "Save full-screen PNG captures directly to Desktop.", "System", True, "PNG Comp", 6, "Say 'Take a screenshot' anytime."),
    ("Active Window Detector", "Track foreground window title for smart context.", "System", True, "Poll ms", 250, "Lets Clicky know which app you are looking at."),
    ("Workstation Lock", "Lock your Windows session immediately by voice.", "System", True, "Confirm", 0, "Say 'Lock my PC' when stepping away."),
    ("Task Manager Launcher", "Open Windows Task Manager directly by voice.", "System", True, "Priority", 1, "Say 'Open Task Manager'."),
    ("Windows Settings Opener", "Launch Windows Settings panels quickly.", "System", True, "Fast Load", 1, "Say 'Open Windows Settings'."),
    ("Recycle Bin Cleaner", "Empty Windows Recycle Bin safely on command.", "System", False, "Silent", 1, "Say 'Empty recycle bin'."),
    ("Network & Ping Check", "Verify active internet and API reachability.", "System", True, "Timeout s", 15, "Keeps persistent HTTPS keep-alive connections."),
    ("Power & Battery Status", "Report laptop battery percentage and charging state.", "System", True, "Warn %", 20, "Ask 'What is my battery percentage?'."),
    ("High-DPI Scaling Sync", "Match coordinates accurately across 100%-200% DPI.", "System", True, "Per-Mon DPI", 2, "Ensures exact click alignment on 4K displays."),
    ("Tray Background Mode", "Keep Clicky running cleanly when window is closed.", "System", True, "Minimize", 1, "Click X to hide window while orb stays live."),
    ("StackTrace Explainer", "Diagnose Python, JS, or C# tracebacks on screen.", "Developer", True, "Depth", 5, "Ask 'Explain this traceback' with your IDE open."),
    ("Terminal Command Helper", "Generate exact PowerShell, Bash, or Git commands.", "Developer", True, "Shell Type", 1, "Ask 'How do I undo my last git commit?'."),
    ("JSON Structure Linter", "Validate and explain copied JSON payloads.", "Developer", True, "Indent", 2, "Copy JSON and ask 'Is this valid JSON?'."),
    ("Regex Pattern Builder", "Create clean regular expressions from plain English.", "Developer", True, "Flavor", 1, "Ask 'Regex for matching hex color codes'."),
    ("Git Workflow Assistant", "Help with branches, merges, stashes, and diffs.", "Developer", True, "Concise", 1, "Ask quick Git questions hands-free."),
    ("Localhost Port Lookup", "Identify common dev server ports and services.", "Developer", True, "Range", 8000, "Ask 'What usually runs on port 5432?'."),
    ("Hex & RGB Converter", "Translate between Hex, RGB, and HSL color values.", "Developer", True, "Alpha", 1, "Ask 'Convert #7c5cff to RGB'."),
    ("Base64 Encode / Decode", "Encode or decode short copied Base64 strings.", "Developer", True, "UTF-8", 1, "Copy a Base64 string and ask 'Decode this'."),
    ("API Status Code Lookup", "Explain HTTP 4xx and 5xx error codes instantly.", "Developer", True, "Detail", 2, "Ask 'What does HTTP 429 mean?'."),
    ("Code Refactor Advisor", "Suggest cleaner patterns for copied functions.", "Developer", True, "Strictness", 75, "Copy a function and ask 'How can I simplify this?'."),
    ("Persistent Memory Vault", "Store permanent facts across Windows restarts.", "AI Core", True, "Max Facts", 40, "Say 'Remember...' to save facts permanently."),
    ("User Profile Context", "Personalize answers using your saved preferences.", "AI Core", True, "Weight", 100, "Keeps your custom rules active in every prompt."),
    ("Friend & Team Roster", "Remember usernames and aliases for your group.", "AI Core", True, "Entries", 20, "Helps Clicky recognize friends' names in chat."),
    ("120B Reasoning Engine", "Primary high-intelligence model for complex tasks.", "AI Core", True, "Max Tokens", 240, "Uses openai/gpt-oss-120b for top accuracy."),
    ("70B Fast Fallback", "Automatic backup LLM if primary hits rate limits.", "AI Core", True, "Retries", 2, "Ensures zero downtime during heavy usage."),
    ("Gemini Vision Dual-Core", "Optional Google Gemini 2.5 Flash vision pipeline.", "AI Core", True, "Temp x10", 2, "Add a Gemini key in API Credentials to enable."),
    ("Keep-Alive HTTP Pool", "Reuse TLS sockets for sub-second API responses.", "AI Core", True, "Pool TTL", 15, "Cuts network handshake latency on every turn."),
    ("Zero-Temp Audio Cleanup", "Automatically shred temporary WAV recordings.", "AI Core", True, "Secure Del", 1, "Deletes voice buffer immediately after STT."),
    ("Custom Accent Engine", "Live-sync custom hex colors across UI and orb.", "AI Core", True, "Glow Alpha", 245, "Customize in Theme & Configs anytime."),
    ("Portable Single-EXE", "Self-contained distribution ready to share online.", "AI Core", True, "Bundle v2", 1, "Zero Python install needed on target PCs."),
]

_MODULE_INIT_ENABLED = {m[0]: m[3] for m in _RAW_BASE_100}
_MODULE_TIPS = {m[0]: m[6] for m in _RAW_BASE_100}


def _build_exact_278_catalog():
    out = []
    seen = set()
    for title, desc, cat, def_on, param_name, dval, tip in _RAW_BASE_100:
        seen.add(title)
        mx = max(100, dval * 2 if dval > 0 else 10)
        out.append((title, cat, desc, dval, 0, mx, param_name))

    domains = [
        ("Gaming & Esports", [
            ("FPS Crosshair Reticle", "Center-screen customizable aiming dot overlay", 6, 1, 20, "px"),
            ("Burst Auto-Clicker", "Configurable clicks-per-second rapid trigger", 12, 1, 30, "cps"),
            ("Anti-AFK Nudge Timer", "Subtle cursor keep-alive interval", 25, 5, 120, "sec"),
            ("Discord Rich Presence", "Live Bond Level and Mood status on Discord", 15, 5, 60, "sec"),
            ("Boss Panic Key Hide", "Instant minimize and audio mute emergency trigger", 1, 1, 5, "lvl"),
            ("Per-App Audio Mixer", "Individual volume ducking for Discord and games", 50, 0, 100, "%"),
            ("Game Crafting Overlay", "Quick item recipe lookup card in-game", 8, 3, 30, "sec"),
            ("Clutch & Death Counter", "Transparent session score tracker pill", 1, 1, 10, "step"),
            ("Keyboard Clack Mic Gate", "Auto-suppresses loud mechanical key spikes", 65, 10, 100, "%"),
            ("High-Performance Power Plan", "Forces Windows Ultimate/High Performance mode", 100, 50, 100, "%"),
            ("DNS Latency Flush", "Clears stale routing cache before matches", 1, 1, 10, "x"),
            ("Controller Plug-In Greeter", "Reacts when USB gamepads or headsets connect", 1, 1, 5, "lvl"),
        ]),
        ("Visual FX & Laser", [
            ("Screen Laser Pen Width", "Stroke thickness for Alt+L screen annotations", 5, 1, 18, "px"),
            ("Laser Trail Fade Duration", "How long drawn laser lines glow on screen", 2, 1, 10, "sec"),
            ("Cursor Spotlight Dimmer", "Focus circle radius around mouse pointer", 180, 60, 500, "px"),
            ("Matrix Code Rain Overlay", "Neon digital rain screensaver density", 45, 10, 100, "%"),
            ("Orb Bounce Gravity", "Physics bounce elasticity when flinging orb", 78, 45, 95, "%"),
            ("Orb Clone Swarm Count", "Number of mini companion orbs chasing cursor", 5, 2, 12, "orbs"),
            ("Monitor Edge Beat Glow", "Audio-reactive neon border pulse intensity", 60, 10, 100, "%"),
            ("Glass Reply Bubble Scale", "Size multiplier for floating response cards", 100, 75, 150, "%"),
            ("Live Mic Waveform Ring", "Audio-reactive ring sensitivity while listening", 85, 20, 150, "%"),
            ("Dynamic Mood Aura Shift", "Color-shifting halo synced to active Mood", 100, 20, 100, "%"),
            ("Multi-Monitor Orbit Clamp", "Smooth edge-clamping across multiple displays", 12, 0, 60, "px"),
            ("Subtle Orb Idle Float", "Vertical breathing hover amplitude", 4, 1, 15, "px"),
        ]),
        ("AI & Creator Studio", [
            ("Chess AI Lookahead Depth", "Tactical evaluation strength in Clicky Chess", 2, 1, 3, "ply"),
            ("AI Mini-App Sandbox", "Generates playable HTML5/JS games on command", 1, 1, 3, "tier"),
            ("Smart Clipboard Debugger", "Explains or fixes copied code errors instantly", 1, 1, 5, "lvl"),
            ("Live OCR Text Grabber", "Extracts unselectable text from screen regions", 90, 50, 100, "%"),
            ("Active Window Summarizer", "Reads active window context for quick recaps", 3, 1, 10, "lines"),
            ("Continuous Voice Dictation", "Hands-free live typing into active text fields", 1, 1, 5, "lvl"),
            ("Wake-Word Mic Sensitivity", "Trigger threshold for Hey Clicky voice activation", 40, 10, 100, "%"),
            ("One-Breath Siri Parser", "Executes full commands spoken right after wake word", 1, 1, 5, "lvl"),
            ("Dual-Tier Smart Router", "Auto-switches 8B reflex and 120B genius models", 1, 1, 3, "tier"),
            ("Code Error Auto-Watcher", "Detects Python/JS tracebacks in active terminals", 5, 2, 30, "sec"),
            ("Strong Password Generator", "Creates cryptographic tokens straight to clipboard", 20, 12, 64, "chars"),
            ("Instant Unit & Math Solver", "Zero-latency arithmetic and currency converter", 1, 1, 5, "lvl"),
        ]),
        ("System & Guardian", [
            ("Telemetry HUD Refresh", "Update interval for CPU, RAM, and Ping pill", 3, 1, 15, "sec"),
            ("Always-on-Top Window Pin", "Locks active window above fullscreen borderless apps", 1, 1, 5, "lvl"),
            ("Downloads Folder Sorter", "Auto-sorts Images, Installers, Zips, and Docs", 1, 1, 10, "x"),
            ("Temp Cache Auto-Purge", "Cleans Windows temporary junk files safely", 1, 1, 10, "x"),
            ("RAM Bloat Process Watch", "Flags high-memory background processes", 80, 50, 95, "%"),
            ("Wi-Fi & Ping Health Probe", "Measures live latency to 1.1.1.1 edge servers", 1, 1, 10, "x"),
            ("Large File SSD Hunter", "Scans user folders for oversized unused files", 500, 100, 2000, "MB"),
            ("Download SHA-256 Verifier", "Computes integrity hashes for new installers", 1, 1, 5, "lvl"),
            ("AFK Room Sentry Alert", "Monitors mic spikes while workstation is guarded", 70, 20, 100, "%"),
            ("Windows Startup Auto-Run", "Launches Clicky silently on Windows sign-in", 1, 1, 5, "lvl"),
            ("Screen Ruler Pixel Measure", "Measures exact pixel width and height on screen", 1, 1, 5, "lvl"),
            ("Color Eyedropper Picker", "Grabs exact HEX and RGB color under cursor", 1, 1, 5, "lvl"),
        ]),
        ("Focus & Productivity", [
            ("Focus Ambient Rain Audio", "Warm stereo brown-noise focus generator volume", 35, 5, 100, "%"),
            ("Pomodoro Focus Ring", "Visual countdown timer around Clicky orb", 25, 5, 90, "min"),
            ("Break Hydration Reminder", "Gentle stretch and water nudge interval", 45, 15, 120, "min"),
            ("Clipboard History Vault", "Stores recent copied text snippets for quick reuse", 20, 5, 50, "items"),
            ("Desktop Sticky Notes", "Translucent dark-glass pinned note cards", 90, 40, 100, "%"),
            ("Task Auto-Scheduler Block", "Default focus block duration for unscheduled tasks", 30, 15, 90, "min"),
            ("Hype Deadline Nudges", "Spoken and visual alerts when reminders hit zero", 1, 1, 5, "lvl"),
            ("Daily Morning Briefing", "Recaps weather, tasks, and Bond streak on command", 1, 1, 5, "lvl"),
            ("Quick QR Code Generator", "Turns copied URLs into scannable QR popups", 240, 120, 400, "px"),
            ("Profile Backup Exporter", "Saves themes, XP, tasks, and snippets to JSON", 1, 1, 5, "lvl"),
        ]),
    ]

    for cat, entries in domains:
        for title, desc, dval, mn, mx, unit in entries:
            if len(out) >= 278:
                break
            if title not in seen:
                seen.add(title)
                out.append((title, cat, desc, dval, mn, mx, unit))
                _MODULE_INIT_ENABLED.setdefault(title, True)
                _MODULE_TIPS.setdefault(title, desc)

    slot_cats = ["Executor & Macros", "Gaming & Esports", "AI & Creator Studio", "System & Guardian", "Focus & Productivity"]
    idx = 1
    while len(out) < 278:
        cat = slot_cats[(idx - 1) % len(slot_cats)]
        t = f"Pro Automation Slot #{idx:03d}"
        if t not in seen:
            seen.add(t)
            desc = f"Custom programmable trigger & slider slot #{idx} for {cat}"
            out.append((t, cat, desc, 50, 0, 100, "%"))
            _MODULE_INIT_ENABLED.setdefault(t, True)
            _MODULE_TIPS.setdefault(t, desc)
        idx += 1
    return out[:278]


MODULES_CATALOG = _build_exact_278_catalog()
assert len(MODULES_CATALOG) == 278, f"Expected 278 modules, got {len(MODULES_CATALOG)}"
assert all(isinstance(m, tuple) and len(m) == 7 for m in MODULES_CATALOG)

_CAT_GROUPS = {
    "All Modules": None,
    "Voice": {"Voice"},
    "Vision": {"Vision", "Visual FX & Laser"},
    "Automation": {"Automation", "Executor & Macros"},
    "Web": {"Web"},
    "Gaming": {"Gaming", "Gaming & Esports"},
    "Productivity": {"Productivity", "Focus & Productivity"},
    "Media": {"Media"},
    "System": {"System", "System & Guardian"},
    "Developer": {"Developer"},
    "AI Core": {"AI Core", "AI & Creator Studio"},
}


# --- Themes, State, Tasks, Bond, Snippets, Trophies & Telemetry ---
DEFAULT_PALETTE = {
    "accent": "#7c5cff", "bg_main": "#07080f", "bg_sidebar": "#0a0b14",
    "bg_card": "#0c0e1b", "border": "#191c32", "text_main": "#f8fafc"
}

THEME_PRESETS = {
    "Obsidian Lavender": {"accent": "#7c5cff", "bg_main": "#07080f", "bg_sidebar": "#0a0b14", "bg_card": "#0c0e1b", "border": "#191c32", "text_main": "#f8fafc"},
    "Midnight Cyan": {"accent": "#0ea5e9", "bg_main": "#050b12", "bg_sidebar": "#08101a", "bg_card": "#0b1624", "border": "#162a42", "text_main": "#f0f9ff"},
    "Phantom Crimson": {"accent": "#f43f5e", "bg_main": "#0d0609", "bg_sidebar": "#14090d", "bg_card": "#1b0c12", "border": "#331621", "text_main": "#fff1f2"},
    "Emerald Matrix": {"accent": "#10b981", "bg_main": "#050d0a", "bg_sidebar": "#081410", "bg_card": "#0b1c16", "border": "#15362a", "text_main": "#ecfdf5"},
    "OLED Pitch Black": {"accent": "#a855f7", "bg_main": "#000000", "bg_sidebar": "#050507", "bg_card": "#0a0a0e", "border": "#1c1c26", "text_main": "#ffffff"},
    "Arctic Slate": {"accent": "#6366f1", "bg_main": "#0f172a", "bg_sidebar": "#1e293b", "bg_card": "#1e293b", "border": "#334155", "text_main": "#f8fafc"},
}

FEATURED_THEMES = {
    "Synapse Violet (Default)": {"bg_main": "#07080f", "bg_sidebar": "#0a0b14", "bg_card": "#0c0e1b", "border": "#1b1e36", "accent": "#7c5cff", "text_main": "#f8fafc"},
    "Obsidian Crimson": {"bg_main": "#0d0609", "bg_sidebar": "#12080c", "bg_card": "#170b10", "border": "#33141f", "accent": "#f43f5e", "text_main": "#fff1f2"},
    "Cyber Mint": {"bg_main": "#050d0c", "bg_sidebar": "#081412", "bg_card": "#0b1c19", "border": "#133831", "accent": "#10b981", "text_main": "#ecfdf5"},
    "Arctic Frost": {"bg_main": "#070b12", "bg_sidebar": "#0a101a", "bg_card": "#0e1624", "border": "#1b2b45", "accent": "#38bdf8", "text_main": "#f0f9ff"},
    "Gold Prestige": {"bg_main": "#0d0b06", "bg_sidebar": "#141008", "bg_card": "#1c170b", "border": "#3b2f14", "accent": "#f59e0b", "text_main": "#fffbeb"},
    "Vaporwave Neon": {"bg_main": "#0b0614", "bg_sidebar": "#10081c", "bg_card": "#160c26", "border": "#2e1752", "accent": "#ec4899", "text_main": "#fdf2f8"},
}


def _hex_to_rgba(hex_str, alpha=245):
    h = str(hex_str).lstrip("#")
    return (int(h[0:2], 16), int(h[2:4], 16), int(h[4:6], 16), alpha) if len(h) == 6 else (124, 92, 255, alpha)


def load_v30_state():
    try:
        if os.path.exists(STATE_FILE):
            return json.load(open(STATE_FILE, "r", encoding="utf-8"))
    except Exception:
        pass
    return {}


def save_v30_state(orb, palette, orb_size=64, custom_path=None):
    try:
        data = {
            "palette": dict(palette),
            "orb_size": orb_size,
            "voice_pref": getattr(orb, "voice_pref", "Kid (Ana Neural)"),
            "voice_rate": getattr(orb, "voice_rate", 2),
            "hotkey_vk": getattr(orb, "hotkey_vk", 0xDC),
            "wake_enabled": bool(getattr(orb, "wake_enabled", True)),
            "bot_name": getattr(orb, "bot_name", "Clicky"),
            "hud_enabled": bool(getattr(orb, "hud_enabled", False)),
            "anti_afk": bool(getattr(orb, "anti_afk", False)),
            "clip_enabled": bool(getattr(orb, "clip_enabled", True)),
            "game_only_clip": bool(getattr(orb, "game_only_clip", True)),
            "discord_client_id": str(getattr(orb, "discord_client_id", DEFAULT_DISCORD_CLIENT_ID)),
            "clip_mic_enabled": bool(getattr(orb, "clip_mic_enabled", True)),
            "orb_skin": str(getattr(orb, "orb_skin", "Star Core")),
            "crosshair_enabled": bool(getattr(orb, "crosshair_enabled", False)),
            "mod_flags": getattr(orb, "mod_flags", {}),
            "mod_values": getattr(orb, "mod_values", {}),
            "mod_aliases": getattr(orb, "mod_aliases", {}),
        }
        target = custom_path if custom_path else STATE_FILE
        json.dump(data, open(target, "w", encoding="utf-8"), indent=2)
    except Exception:
        pass


def _get_sys_telemetry():
    try:
        class MEMORYSTATUSEX(ctypes.Structure):
            _fields_ = [
                ("dwLength", ctypes.c_ulong), ("dwMemoryLoad", ctypes.c_ulong),
                ("ullTotalPhys", ctypes.c_ulonglong), ("ullAvailPhys", ctypes.c_ulonglong),
                ("ullTotalPageFile", ctypes.c_ulonglong), ("ullAvailPageFile", ctypes.c_ulonglong),
                ("ullTotalVirtual", ctypes.c_ulonglong), ("ullAvailVirtual", ctypes.c_ulonglong),
                ("sullAvailExtendedVirtual", ctypes.c_ulonglong)
            ]
        mem = MEMORYSTATUSEX(dwLength=ctypes.sizeof(MEMORYSTATUSEX))
        ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(mem))
        ram_pct = mem.dwMemoryLoad
    except Exception:
        ram_pct = 0
    has_key = "API READY" if os.path.exists(GROQ_KEY_FILE) else "NO API KEY"
    return f"RAM {ram_pct}%  •  {has_key}  •  ALT+SPACE PALETTE"


def get_live_telemetry():
    cpu_pct, ram_pct, ping_ms = 0, 0, "--"
    try:
        class MEMORYSTATUSEX(ctypes.Structure):
            _fields_ = [
                ("dwLength", ctypes.c_ulong), ("dwMemoryLoad", ctypes.c_ulong),
                ("ullTotalPhys", ctypes.c_ulonglong), ("ullAvailPhys", ctypes.c_ulonglong),
                ("ullTotalPageFile", ctypes.c_ulonglong), ("ullAvailPageFile", ctypes.c_ulonglong),
                ("ullTotalVirtual", ctypes.c_ulonglong), ("ullAvailVirtual", ctypes.c_ulonglong),
                ("sullAvailExtendedVirtual", ctypes.c_ulonglong)
            ]
        ms = MEMORYSTATUSEX(dwLength=ctypes.sizeof(MEMORYSTATUSEX))
        ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(ms))
        ram_pct = int(ms.dwMemoryLoad)
    except Exception:
        pass
    try:
        out = subprocess.check_output(["ping", "-n", "1", "-w", "400", "1.1.1.1"], creationflags=0x08000000, timeout=2).decode("utf-8", errors="ignore")
        m = re.search(r"time[=<](\d+)ms", out, re.I)
        if m:
            ping_ms = f"{m.group(1)}ms"
    except Exception:
        pass
    try:
        out_c = subprocess.check_output(["wmic", "cpu", "get", "loadpercentage"], creationflags=0x08000000, timeout=2).decode("utf-8", errors="ignore")
        nums = [int(x) for x in out_c.split() if x.isdigit()]
        if nums:
            cpu_pct = nums[0]
    except Exception:
        pass
    return cpu_pct, ram_pct, ping_ms


def load_tasks():
    try:
        if os.path.exists(TASKS_FILE):
            return json.load(open(TASKS_FILE, "r", encoding="utf-8"))
    except Exception:
        pass
    return []


def save_tasks(items):
    try:
        json.dump(items, open(TASKS_FILE, "w", encoding="utf-8"), indent=2)
    except Exception:
        pass


def add_task_item(title, due_ts=None, due_label="Anytime"):
    items = load_tasks()
    items.append({"title": title, "due_ts": due_ts, "due_label": due_label, "done": False, "notified": False})
    save_tasks(items)


DEFAULT_BOND = {
    "enabled": True,
    "xp": 35,
    "streak": 1,
    "mood": "Hyped",
    "macros": [
        {"trigger": "gaming mode", "steps": ["open Discord", "open Steam", "volume up"]},
        {"trigger": "focus mode", "steps": ["mute", "take a screenshot"]},
    ],
}


def load_bond():
    d = dict(DEFAULT_BOND)
    try:
        if os.path.exists(BOND_FILE):
            raw = json.load(open(BOND_FILE, "r", encoding="utf-8"))
            if isinstance(raw, dict):
                d.update(raw)
    except Exception:
        pass
    return d


def get_bond_level_info(xp):
    lvl = max(1, (int(xp) // 50) + 1)
    prog = int(xp) % 50
    titles = {1: "Acquaintance", 2: "Co-Pilot", 3: "Trusted Ally", 4: "Best Friend", 5: "Soulbound"}
    title = titles.get(lvl, "Legend Tier")
    code_seed = hashlib.sha256(f"ZERKZ-CLICKY-EA-{lvl}-{os.environ.get('USERNAME','USER')}".encode()).hexdigest()[:8].upper()
    ea_code = f"ZERKZ-EA-{code_seed}" if lvl >= 3 else "LOCKED (Reach Lv.3)"
    return lvl, prog, title, ea_code


def report_ea_eligibility(bond_dict):
    try:
        lvl, _, title, ea_code = get_bond_level_info(bond_dict.get("xp", 35))
        reg_dir = os.path.join(os.environ.get("LOCALAPPDATA", BASE_DIR), "Clicky", "telemetry_queue")
        os.makedirs(reg_dir, exist_ok=True)
        uname = os.environ.get("USERNAME", "Player")
        rec = {
            "user": uname,
            "level": lvl,
            "xp": int(bond_dict.get("xp", 35)),
            "title": title,
            "ea_code": ea_code,
            "eligible": lvl >= 3,
            "updated_at": time.strftime("%Y-%m-%d %H:%M:%S"),
        }
        open(os.path.join(reg_dir, f"{uname}.json"), "w", encoding="utf-8").write(json.dumps(rec, indent=2))
        if lvl >= 3 and EA_WEBHOOK_URL.startswith("http"):
            payload = {"content": f"**[Clicky Early Access Unlock]** User `{uname}` reached **Level {lvl} ({rec['xp']} XP)** — Code: `{ea_code}`"}
            req = urllib.request.Request(EA_WEBHOOK_URL, data=json.dumps(payload).encode("utf-8"), headers={"Content-Type": "application/json", "User-Agent": "Clicky-Telemetry/1.0"})
            urllib.request.urlopen(req, timeout=5)
    except Exception:
        pass


def save_bond(d):
    try:
        json.dump(d, open(BOND_FILE, "w", encoding="utf-8"), indent=2)
        report_ea_eligibility(d)
    except Exception:
        pass


def set_windows_startup(enable):
    try:
        key_path = r"Software\Microsoft\Windows\CurrentVersion\Run"
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, key_path, 0, winreg.KEY_SET_VALUE) as k:
            if enable:
                exe_target = sys.executable if getattr(sys, "frozen", False) else f'"{sys.executable}" "{os.path.abspath(__file__)}"'
                winreg.SetValueEx(k, "ClickyCompanion", 0, winreg.REG_SZ, exe_target)
            else:
                try:
                    winreg.DeleteValue(k, "ClickyCompanion")
                except FileNotFoundError:
                    pass
        return True
    except Exception:
        return False


def is_windows_startup_enabled():
    try:
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, r"Software\Microsoft\Windows\CurrentVersion\Run", 0, winreg.KEY_READ) as k:
            val, _ = winreg.QueryValueEx(k, "ClickyCompanion")
            return bool(val)
    except Exception:
        return False


def load_snippets():
    try:
        if os.path.exists(SNIPPETS_FILE):
            return json.load(open(SNIPPETS_FILE, "r", encoding="utf-8"))
    except Exception:
        pass
    return [
        {"name": "GGWP Macro", "text": "ggwp! Great game everyone!"},
        {"name": "Flush DNS", "text": "ipconfig /flushdns"},
    ]


def save_snippets(items):
    try:
        json.dump(items, open(SNIPPETS_FILE, "w", encoding="utf-8"), indent=2)
    except Exception:
        pass


ALL_TROPHIES = [
    ("first_boot", "Awakened", "Launched Clicky Release 8.0 Pro Edition"),
    ("bond_lv3", "Soulbound Ally", "Reached Friendship Bond Level 3+"),
    ("clean_desk", "Neat Freak", "Sorted Downloads folder with 1 command"),
    ("pin_master", "Window Boss", "Pinned a window Always-on-Top"),
    ("laser_pro", "Laser Vision", "Activated the Screen Laser Pointer"),
    ("zen_focus", "Deep Flow", "Started the Focus Ambient Audio generator"),
    ("clip_lord", "Clip Master", "Saved a gameplay replay clip"),
]


def load_trophies():
    try:
        if os.path.exists(TROPHIES_FILE):
            return set(json.load(open(TROPHIES_FILE, "r", encoding="utf-8")))
    except Exception:
        pass
    return {"first_boot"}


def unlock_trophy(tid, orb=None):
    unlocked = load_trophies()
    if tid not in unlocked:
        unlocked.add(tid)
        try:
            json.dump(list(unlocked), open(TROPHIES_FILE, "w", encoding="utf-8"))
        except Exception:
            pass
        if orb:
            title = next((t[1] for t in ALL_TROPHIES if t[0] == tid), tid)
            orb.signals.show_note.emit(f"Trophy Unlocked: {title} (+15 XP)!")
            orb.bond["xp"] = int(orb.bond.get("xp", 35)) + 15
            save_bond(orb.bond)


def _rpc_send(pipe, op, obj):
    raw = json.dumps(obj).encode("utf-8")
    pipe.write(struct.pack("<II", op, len(raw)) + raw)
    pipe.flush()


def _rpc_read_exact(pipe, n):
    buf = bytearray()
    while len(buf) < n:
        ch = pipe.read(n - len(buf))
        if not ch:
            raise EOFError("Discord IPC disconnected")
        buf.extend(ch)
    return bytes(buf)


def _rpc_recv(pipe):
    hdr = _rpc_read_exact(pipe, 8)
    op, ln = struct.unpack("<II", hdr)
    if ln > 1048576:
        raise ValueError("Invalid Discord IPC frame")
    data = _rpc_read_exact(pipe, ln)
    return op, json.loads(data.decode("utf-8", errors="ignore"))


def _start_discord_rpc_daemon(orb):
    if getattr(orb, "_rpc_started", False):
        return
    orb._rpc_started = True

    def _rpc_loop():
        pipe = None
        active_cid = ""
        start_ts = int(time.time())
        while True:
            enabled = bool(getattr(orb, "mod_flags", {}).get("Discord Rich Presence", True))
            cid = str(getattr(orb, "discord_client_id", DEFAULT_DISCORD_CLIENT_ID)).strip()
            if not enabled or not cid.isdigit() or len(cid) < 15:
                if pipe is not None:
                    try:
                        _rpc_send(pipe, 1, {"cmd": "SET_ACTIVITY", "args": {"pid": os.getpid()}, "nonce": str(int(time.time() * 1000))})
                        _rpc_recv(pipe)
                    except Exception:
                        pass
                    try:
                        pipe.close()
                    except Exception:
                        pass
                    pipe = None
                orb.rpc_status = "Disabled" if not enabled else "Needs Discord App ID"
                time.sleep(2.5)
                continue

            if pipe is not None and cid != active_cid:
                try:
                    pipe.close()
                except Exception:
                    pass
                pipe = None

            try:
                if pipe is None:
                    for i in range(10):
                        p_path = rf"\\.\pipe\discord-ipc-{i}"
                        try:
                            cand = open(p_path, "r+b", buffering=0)
                        except OSError:
                            continue
                        try:
                            _rpc_send(cand, 0, {"v": 1, "client_id": cid})
                            op, resp = _rpc_recv(cand)
                            if op == 2 or resp.get("evt") == "ERROR":
                                msg = resp.get("message") or resp.get("data", {}).get("message") or "Invalid Client ID"
                                orb.rpc_status = f"Discord rejected ID: {msg}"
                                cand.close()
                                break
                            pipe = cand
                            active_cid = cid
                            uname = resp.get("data", {}).get("user", {}).get("username", "Discord")
                            orb.rpc_status = f"Connected ({uname})"
                            break
                        except Exception:
                            try:
                                cand.close()
                            except Exception:
                                pass
                    if pipe is None:
                        if "rejected" not in str(getattr(orb, "rpc_status", "")):
                            orb.rpc_status = "Waiting for Discord desktop app..."
                        time.sleep(6)
                        continue

                lvl, _, btitle, _ = get_bond_level_info(orb.bond.get("xp", 35))
                mood = orb.bond.get("mood", "Hyped")
                gname = ""
                if hasattr(orb, "replay_mgr") and orb.replay_mgr.recording_now and orb.replay_mgr.active_game_title:
                    gname = f"In Game: {orb.replay_mgr.active_game_title[:32]}"
                state_txt = gname if gname else "Clicky 8.0 AI Companion (by Zerkz)"

                payload = {
                    "cmd": "SET_ACTIVITY",
                    "args": {
                        "pid": os.getpid(),
                        "activity": {
                            "type": 0,
                            "details": f"Bond Lv.{lvl} ({btitle}) • {mood} Mode",
                            "state": state_txt,
                            "timestamps": {"start": start_ts},
                            "assets": {
                                "large_image": "clicky_orb",
                                "large_text": f"{getattr(orb, 'bot_name', 'Clicky')} AI Companion",
                            },
                        },
                    },
                    "nonce": str(int(time.time() * 1000)),
                }
                _rpc_send(pipe, 1, payload)
                op, resp = _rpc_recv(pipe)
                if op == 2 or resp.get("evt") == "ERROR":
                    raise RuntimeError(resp.get("data", {}).get("message", "RPC error"))
            except Exception:
                if pipe is not None:
                    try:
                        pipe.close()
                    except Exception:
                        pass
                pipe = None
                orb.rpc_status = "Reconnecting to Discord..."
            time.sleep(10)

    threading.Thread(target=_rpc_loop, daemon=True).start()


def _start_anti_afk_daemon(orb):
    def _afk_loop():
        step = 1
        while True:
            if getattr(orb, "anti_afk", False):
                try:
                    ctypes.windll.user32.mouse_event(0x0001, step, 0, 0, 0)
                    step = -step
                except Exception:
                    pass
            secs = max(5, int(getattr(orb, "mod_values", {}).get("Anti-AFK Nudge Timer", 25)))
            time.sleep(secs)
    threading.Thread(target=_afk_loop, daemon=True).start()


def toggle_focus_ambient(force_state=None, vol_pct=35):
    target = (not _FOCUS_AUDIO_ON[0]) if force_state is None else bool(force_state)
    _FOCUS_AUDIO_ON[0] = target
    if target:
        gain = max(0.03, min(0.35, (float(vol_pct) / 100.0) * 0.4))

        def _audio_gen():
            def _cb(outdata, frames, time_info, status):
                if not _FOCUS_AUDIO_ON[0]:
                    raise sd.CallbackStop()
                white = np.random.uniform(-1.0, 1.0, (frames, 2)).astype(np.float32)
                b = np.cumsum(white, axis=0) * 0.016
                b = np.tanh(b) * gain
                outdata[:] = b
            try:
                with sd.OutputStream(samplerate=22050, channels=2, dtype="float32", callback=_cb):
                    while _FOCUS_AUDIO_ON[0]:
                        time.sleep(0.2)
            except Exception:
                _FOCUS_AUDIO_ON[0] = False

        threading.Thread(target=_audio_gen, daemon=True).start()
    return _FOCUS_AUDIO_ON[0]


def organize_downloads_folder():
    dl = os.path.join(os.environ.get("USERPROFILE", ""), "Downloads")
    if not os.path.exists(dl):
        return 0
    buckets = {
        "Images": (".png", ".jpg", ".jpeg", ".gif", ".webp", ".svg"),
        "Installers": (".exe", ".msi"),
        "Archives": (".zip", ".rar", ".7z", ".tar", ".gz"),
        "Documents": (".pdf", ".docx", ".txt", ".xlsx", ".csv", ".pptx"),
    }
    moved = 0
    for fn in os.listdir(dl):
        full = os.path.join(dl, fn)
        if not os.path.isfile(full):
            continue
        ext = os.path.splitext(fn)[1].lower()
        for folder, exts in buckets.items():
            if ext in exts:
                dest_dir = os.path.join(dl, folder)
                os.makedirs(dest_dir, exist_ok=True)
                try:
                    shutil.move(full, os.path.join(dest_dir, fn))
                    moved += 1
                except Exception:
                    pass
                break
    return moved


# --- Overlays: Laser Pen, Telemetry HUD, Glass Reply Bubble ---
from collections import deque

CLIPS_DIR = os.path.join(os.environ.get("USERPROFILE", BASE_DIR), "Videos", "Clicky Clips")
REPLAY_TMP_DIR = os.path.join(os.environ.get("TEMP", BASE_DIR), "ClickyReplay")

_NON_GAME_EXES = {
    "explorer.exe", "chrome.exe", "msedge.exe", "firefox.exe", "brave.exe",
    "opera.exe", "operagx.exe", "vivaldi.exe", "discord.exe", "discordptb.exe",
    "discordcanary.exe", "spotify.exe", "clicky.exe", "python.exe", "pythonw.exe",
    "powershell.exe", "pwsh.exe", "cmd.exe", "windowsterminal.exe", "code.exe",
    "devenv.exe", "notepad.exe", "notepad++.exe", "taskmgr.exe", "vlc.exe",
    "shellexperiencehost.exe", "searchhost.exe", "startmenuexperiencehost.exe",
    "lockapp.exe", "applicationframehost.exe", "systemsettings.exe", "steam.exe",
    "steamwebhelper.exe", "epicgameslauncher.exe", "prismlauncher.exe",
    "curseforge.exe", "obs64.exe", "obs32.exe", "wmplayer.exe", "snippingtool.exe",
}

_KNOWN_GAME_EXES = {
    "javaw.exe", "java.exe", "minecraft.windows.exe", "robloxplayerbeta.exe",
    "fortniteclient-win64-shipping.exe", "valorant-win64-shipping.exe", "cs2.exe",
    "rocketleague.exe", "gta5.exe", "eldenring.exe", "terraria.exe", "hl2.exe",
    "gmod.exe", "rustclient.exe", "r5apex.exe", "overwatch.exe", "genshinimpact.exe",
    "league of legends.exe", "geometrydash.exe", "stardew valley.exe", "palworld-win64-shipping.exe",
}

_GAME_PATH_HINTS = (
    "\\steamapps\\common\\", "\\epic games\\", "\\riot games\\", "\\xboxgames\\",
    "\\ubisoft\\", "\\ea games\\", "\\battle.net\\", "\\gog galaxy\\games\\",
    "\\instances\\", "\\curseforge\\minecraft\\", "\\modrinth\\",
)


def detect_foreground_game():
    try:
        u = ctypes.windll.user32
        k32 = ctypes.windll.kernel32
        sh32 = ctypes.windll.shell32
        u.GetForegroundWindow.restype = ctypes.c_void_p
        u.MonitorFromWindow.argtypes = [ctypes.c_void_p, ctypes.c_uint]
        u.MonitorFromWindow.restype = ctypes.c_void_p
        k32.OpenProcess.argtypes = [ctypes.c_uint, ctypes.c_bool, ctypes.c_uint]
        k32.OpenProcess.restype = ctypes.c_void_p
        k32.CloseHandle.argtypes = [ctypes.c_void_p]

        hwnd = u.GetForegroundWindow()
        if not hwnd:
            return False, "", None, (0, 0, 1920, 1080)

        pid = ctypes.c_ulong()
        u.GetWindowThreadProcessId(hwnd, ctypes.byref(pid))
        if not pid.value or pid.value == os.getpid():
            return False, "", None, (0, 0, 1920, 1080)

        tbuf = ctypes.create_unicode_buffer(256)
        u.GetWindowTextW(hwnd, tbuf, 256)
        wtitle = (tbuf.value or "").strip()
        if not wtitle or wtitle in ("Program Manager", "Default IME", "MSCTFIME UI"):
            return False, "", None, (0, 0, 1920, 1080)

        full_exe = ""
        hp = k32.OpenProcess(0x1000, False, pid.value)
        if hp:
            try:
                pbuf = ctypes.create_unicode_buffer(520)
                sz = ctypes.c_ulong(520)
                if k32.QueryFullProcessImageNameW(hp, 0, pbuf, ctypes.byref(sz)):
                    full_exe = pbuf.value.strip()
            finally:
                k32.CloseHandle(hp)

        exe_low = os.path.basename(full_exe).lower()
        path_low = full_exe.lower()
        if not exe_low or exe_low in _NON_GAME_EXES:
            return False, "", None, (0, 0, 1920, 1080)

        class _RECT(ctypes.Structure):
            _fields_ = [("left", ctypes.c_long), ("top", ctypes.c_long), ("right", ctypes.c_long), ("bottom", ctypes.c_long)]

        class _MONINFO(ctypes.Structure):
            _fields_ = [("cbSize", ctypes.c_ulong), ("rcMonitor", _RECT), ("rcWork", _RECT), ("dwFlags", ctypes.c_ulong)]

        wr = _RECT()
        u.GetWindowRect(hwnd, ctypes.byref(wr))
        ww, wh = wr.right - wr.left, wr.bottom - wr.top
        if ww < 320 or wh < 240:
            return False, "", None, (0, 0, 1920, 1080)

        mx, my, mw, mh = 0, 0, 1920, 1080
        hmon = u.MonitorFromWindow(hwnd, 2)
        if hmon:
            mi = _MONINFO(cbSize=ctypes.sizeof(_MONINFO))
            if u.GetMonitorInfoW(hmon, ctypes.byref(mi)):
                mx, my = mi.rcMonitor.left, mi.rcMonitor.top
                mw = max(640, mi.rcMonitor.right - mi.rcMonitor.left)
                mh = max(480, mi.rcMonitor.bottom - mi.rcMonitor.top)

        is_fullscreen = (ww >= mw * 0.94 and wh >= mh * 0.94)
        quns = ctypes.c_int(0)
        try:
            sh32.SHQueryUserNotificationState(ctypes.byref(quns))
        except Exception:
            pass
        is_d3d_fs = (quns.value == 3)
        known_game = (exe_low in _KNOWN_GAME_EXES) or any(h in path_low for h in _GAME_PATH_HINTS)

        if is_fullscreen or is_d3d_fs or known_game:
            crop_rect = None
            if not is_fullscreen:
                scr = QGuiApplication.primaryScreen()
                pgeo = scr.geometry() if scr else None
                dpr = scr.devicePixelRatio() if scr else 1.0
                px0 = int((pgeo.x() if pgeo else 0) * dpr)
                py0 = int((pgeo.y() if pgeo else 0) * dpr)
                pw0 = int((pgeo.width() if pgeo else 1920) * dpr)
                ph0 = int((pgeo.height() if pgeo else 1080) * dpr)
                cx = max(0, wr.left - px0)
                cy = max(0, wr.top - py0)
                cw = ((min(pw0 - cx, ww)) // 2) * 2
                ch = ((min(ph0 - cy, wh)) // 2) * 2
                if cw >= 320 and ch >= 240:
                    crop_rect = (cx, cy, cw, ch)
            return True, wtitle[:60], crop_rect, (mx, my, mw, mh)
        return False, "", None, (mx, my, mw, mh)
    except Exception:
        return False, "", None, (0, 0, 1920, 1080)


class ReplayBufferManager:
    def __init__(self, orb):
        self.orb = orb
        self.ff_exe = None
        self.v_enc = "libx264"
        self.cap_mode = "gdigrab"
        self.proc = None
        self.running = False
        self.recording_now = False
        self.audio_ring = deque()
        self.audio_lock = threading.Lock()
        self.clip_lock = threading.Lock()
        self.pa = None
        self.pa_stream = None
        self.a_sr = 48000
        self.a_ch = 2
        self.stream_cursor_t = None
        self.mic_ring = deque()
        self.mic_lock = threading.Lock()
        self.mic_stream = None
        self.mic_sr = 48000
        self.mic_ch = 1
        self.mic_cursor_t = None
        self._probed = False
        self._monitor_thread = None
        self.game_segs = {}
        self.last_game_seen_t = 0.0
        self.active_game_title = ""
        self.active_crop_rect = None

    def _get_ffmpeg(self):
        if not self.ff_exe:
            import imageio_ffmpeg
            self.ff_exe = imageio_ffmpeg.get_ffmpeg_exe()
        return self.ff_exe

    def _probe_pipeline(self):
        if self._probed:
            return
        self._probed = True
        ff = self._get_ffmpeg()
        for enc in ("h264_nvenc", "h264_amf", "h264_qsv", "libx264"):
            try:
                rc = subprocess.run(
                    [ff, "-y", "-f", "lavfi", "-i", "color=c=black:s=640x360:r=30", "-t", "0.15", "-c:v", enc, "-f", "null", "-"],
                    stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, creationflags=0x08000000, timeout=6
                ).returncode
                if rc == 0:
                    self.v_enc = enc
                    break
            except Exception:
                continue
        for cap in ("ddagrab", "gdigrab"):
            try:
                cmd = [ff, "-y"] + self._input_args(cap) + ["-t", "0.15"] + self._enc_args(self.v_enc, cap) + ["-f", "null", "-"]
                rc = subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, creationflags=0x08000000, timeout=6).returncode
                if rc == 0:
                    self.cap_mode = cap
                    return
            except Exception:
                continue
        self.v_enc = "libx264"
        self.cap_mode = "gdigrab"

    def _input_args(self, mode):
        if mode == "ddagrab":
            return ["-f", "lavfi", "-i", "ddagrab=framerate=30:draw_mouse=1"]
        return ["-f", "gdigrab", "-framerate", "30", "-draw_mouse", "1", "-i", "desktop"]

    def _enc_args(self, enc, cap_override=None, extra_vf=None):
        cm = cap_override or self.cap_mode
        vf_parts = []
        if cm == "ddagrab":
            vf_parts.append("hwdownload,format=bgra")
        if extra_vf:
            vf_parts.append(extra_vf)
        vf_parts.append("scale=trunc(iw/2)*2:trunc(ih/2)*2,format=yuv420p")
        vf = ",".join(vf_parts)
        if enc == "h264_nvenc":
            return ["-vf", vf, "-c:v", "h264_nvenc", "-preset", "p1", "-tune", "ll", "-rc", "vbr", "-cq", "23", "-b:v", "8M", "-maxrate", "14M", "-g", "30", "-bf", "0"]
        if enc == "h264_amf":
            return ["-vf", vf, "-c:v", "h264_amf", "-quality", "speed", "-rc", "cqp", "-qp_i", "23", "-qp_p", "23", "-g", "30"]
        if enc == "h264_qsv":
            return ["-vf", vf, "-c:v", "h264_qsv", "-preset", "veryfast", "-global_quality", "24", "-g", "30"]
        return ["-vf", vf, "-c:v", "libx264", "-preset", "ultrafast", "-tune", "zerolatency", "-crf", "26", "-g", "30", "-bf", "0"]

    def _start_audio_loopback(self):
        self._stop_audio_loopback()
        try:
            import pyaudiowpatch as pa
            self.pa = pa.PyAudio()
            lb = self.pa.get_default_wasapi_loopback()
            self.a_ch = max(1, min(2, int(lb["maxInputChannels"])))
            self.a_sr = int(lb["defaultSampleRate"])
            self.stream_cursor_t = None

            def _cb(in_data, frame_count, time_info, status):
                if self.running and self.recording_now:
                    now_t = time.time()
                    dur = frame_count / float(self.a_sr)
                    if self.stream_cursor_t is None:
                        self.stream_cursor_t = now_t - dur
                    gap = (now_t - dur) - self.stream_cursor_t
                    if abs(gap) <= 0.15:
                        c_start_t = self.stream_cursor_t
                        self.stream_cursor_t += dur
                    else:
                        c_start_t = now_t - dur
                        self.stream_cursor_t = now_t
                    with self.audio_lock:
                        self.audio_ring.append((c_start_t, frame_count, bytes(in_data)))
                        cutoff = now_t - 75.0
                        while self.audio_ring and self.audio_ring[0][0] < cutoff:
                            self.audio_ring.popleft()
                else:
                    self.stream_cursor_t = None
                return (None, pa.paContinue)

            self.pa_stream = self.pa.open(
                format=pa.paFloat32,
                channels=self.a_ch,
                rate=self.a_sr,
                input=True,
                input_device_index=lb["index"],
                frames_per_buffer=0,
                stream_callback=_cb,
            )
            self.pa_stream.start_stream()
            if bool(getattr(self.orb, "clip_mic_enabled", True)):
                try:
                    mic_info = self.pa.get_default_input_device_info()
                    self.mic_ch = max(1, min(2, int(mic_info.get("maxInputChannels", 1))))
                    self.mic_sr = int(mic_info.get("defaultSampleRate", self.a_sr))
                    self.mic_cursor_t = None

                    def _mcb(in_data, frame_count, time_info, status):
                        if self.running and self.recording_now and bool(getattr(self.orb, "clip_mic_enabled", True)):
                            now_t = time.time()
                            dur = frame_count / float(self.mic_sr)
                            if self.mic_cursor_t is None:
                                self.mic_cursor_t = now_t - dur
                            gap = (now_t - dur) - self.mic_cursor_t
                            if abs(gap) <= 0.15:
                                c_start_t = self.mic_cursor_t
                                self.mic_cursor_t += dur
                            else:
                                c_start_t = now_t - dur
                                self.mic_cursor_t = now_t
                            with self.mic_lock:
                                self.mic_ring.append((c_start_t, frame_count, bytes(in_data)))
                                cutoff = now_t - 75.0
                                while self.mic_ring and self.mic_ring[0][0] < cutoff:
                                    self.mic_ring.popleft()
                        else:
                            self.mic_cursor_t = None
                        return (None, pa.paContinue)

                    self.mic_stream = self.pa.open(
                        format=pa.paFloat32, channels=self.mic_ch, rate=self.mic_sr,
                        input=True, input_device_index=mic_info["index"],
                        frames_per_buffer=0, stream_callback=_mcb,
                    )
                    self.mic_stream.start_stream()
                except Exception:
                    self.mic_stream = None
        except Exception:
            self._stop_audio_loopback()

    def _stop_audio_loopback(self):
        self.stream_cursor_t = None
        self.mic_cursor_t = None
        try:
            if self.mic_stream:
                self.mic_stream.stop_stream()
                self.mic_stream.close()
        except Exception:
            pass
        self.mic_stream = None
        try:
            if self.pa_stream:
                self.pa_stream.stop_stream()
                self.pa_stream.close()
        except Exception:
            pass
        try:
            if self.pa:
                self.pa.terminate()
        except Exception:
            pass
        self.pa_stream = None
        self.pa = None

    def _start_ffmpeg(self):
        self._stop_ffmpeg()
        os.makedirs(REPLAY_TMP_DIR, exist_ok=True)
        ff = self._get_ffmpeg()
        out_pat = os.path.join(REPLAY_TMP_DIR, "seg_%Y%m%d_%H%M%S.ts")
        cmd = (
            [ff, "-y"] + self._input_args(self.cap_mode) + self._enc_args(self.v_enc) +
            ["-an", "-f", "segment", "-segment_time", "5", "-reset_timestamps", "1", "-strftime", "1", out_pat]
        )
        self.proc = subprocess.Popen(
            cmd, stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, creationflags=0x08000000
        )
        self.stream_cursor_t = None
        self.recording_now = True

    def _stop_ffmpeg(self):
        if self.proc:
            try:
                if self.proc.poll() is None and self.proc.stdin:
                    self.proc.stdin.write(b"q\n")
                    self.proc.stdin.flush()
                    self.proc.wait(timeout=2.2)
            except Exception:
                pass
            try:
                if self.proc.poll() is None:
                    self.proc.kill()
                    self.proc.wait(timeout=1.5)
            except Exception:
                pass
        self.recording_now = False
        self.stream_cursor_t = None
        self.proc = None

    def _prune_old_segments(self, max_age=75.0):
        now = time.time()
        if not os.path.exists(REPLAY_TMP_DIR):
            return
        for fn in os.listdir(REPLAY_TMP_DIR):
            fp = os.path.join(REPLAY_TMP_DIR, fn)
            if fn.endswith(".ts"):
                try:
                    if (now - os.path.getmtime(fp)) > max_age:
                        os.remove(fp)
                        self.game_segs.pop(fn, None)
                except Exception:
                    pass

    def _tag_current_segments(self, is_game, g_title, crop_rect):
        if not os.path.exists(REPLAY_TMP_DIR):
            return
        now = time.time()
        for fn in os.listdir(REPLAY_TMP_DIR):
            if not fn.endswith(".ts"):
                continue
            fp = os.path.join(REPLAY_TMP_DIR, fn)
            try:
                if (now - os.path.getmtime(fp)) <= 6.5:
                    if is_game:
                        self.game_segs[fn] = (g_title, crop_rect)
                    elif fn not in self.game_segs:
                        self.game_segs[fn] = None
            except Exception:
                pass

    def start(self):
        if self.running:
            return
        self.running = True
        shutil.rmtree(REPLAY_TMP_DIR, ignore_errors=True)
        os.makedirs(REPLAY_TMP_DIR, exist_ok=True)
        self.game_segs.clear()

        def _boot():
            try:
                self._probe_pipeline()
                if not self.running:
                    return
                self._start_audio_loopback()
                while self.running:
                    time.sleep(1.0)
                    if not self.running:
                        break
                    game_only = bool(getattr(self.orb, "game_only_clip", True))
                    if game_only:
                        is_game, g_title, crop_rect, _ = detect_foreground_game()
                    else:
                        is_game, g_title, crop_rect = True, "Desktop", None

                    now = time.time()
                    if is_game:
                        self.last_game_seen_t = now
                        self.active_game_title = g_title
                        self.active_crop_rect = crop_rect

                    should_record = (not game_only) or is_game or ((now - self.last_game_seen_t) <= 3.5 and self.last_game_seen_t > 0)
                    with self.clip_lock:
                        if not self.running:
                            break
                        if should_record:
                            if self.proc is None or self.proc.poll() is not None:
                                self._start_ffmpeg()
                            self._tag_current_segments(is_game, g_title, crop_rect)
                        else:
                            if self.proc is not None:
                                self._stop_ffmpeg()
                        self._prune_old_segments(75.0)
            except Exception:
                pass

        self._monitor_thread = threading.Thread(target=_boot, daemon=True)
        self._monitor_thread.start()

    def stop(self):
        self.running = False
        with self.clip_lock:
            self._stop_ffmpeg()
            self._stop_audio_loopback()
            shutil.rmtree(REPLAY_TMP_DIR, ignore_errors=True)
            self.game_segs.clear()

    def save_clip(self, clip_secs=30):
        clip_secs = max(5, min(60, int(clip_secs)))
        if not self.running:
            return None, "Replay Clipper is disabled. Say 'start clipping' or enable it in Pro Tools."
        if not self.clip_lock.acquire(timeout=2.0):
            return None, "Already saving a clip..."
        job_dir = os.path.join(os.environ.get("TEMP", BASE_DIR), f"ClickyClipJob_{int(time.time()*1000)}")
        try:
            was_rec = (self.proc is not None and self.proc.poll() is None)
            self._stop_ffmpeg()
            t_end = time.time()
            with self.audio_lock:
                audio_snap = list(self.audio_ring)
            with self.mic_lock:
                mic_snap = list(self.mic_ring) if bool(getattr(self.orb, 'clip_mic_enabled', True)) else []

            game_only = bool(getattr(self.orb, "game_only_clip", True))
            ts_files = []
            crop_to_use = None
            if os.path.exists(REPLAY_TMP_DIR):
                for fn in os.listdir(REPLAY_TMP_DIR):
                    fp = os.path.join(REPLAY_TMP_DIR, fn)
                    if not (fn.endswith(".ts") and os.path.getsize(fp) > 2048):
                        continue
                    if game_only:
                        meta = self.game_segs.get(fn)
                        if not meta:
                            continue
                        if meta[1] is not None:
                            crop_to_use = meta[1]
                    ts_files.append((os.path.getmtime(fp), fp))
            ts_files.sort(key=lambda x: x[0])

            os.makedirs(job_dir, exist_ok=True)
            copied = []
            for idx, (_, fp) in enumerate(ts_files):
                dst = os.path.join(job_dir, f"seg_{idx:02d}.ts")
                shutil.copy2(fp, dst)
                copied.append(dst)

            if self.running and (not game_only or was_rec):
                self._start_ffmpeg()

            if not copied:
                if game_only:
                    return None, "No gameplay detected yet! Launch a game (or turn off Game-Only Filter in Pro Tools)."
                return None, "Buffer still warming up — try again in a few seconds!"

            ff = self._get_ffmpeg()
            c_txt = os.path.join(job_dir, "concat.txt")
            with open(c_txt, "w", encoding="utf-8") as cf:
                for p in copied:
                    cf.write("file '" + p.replace("\\", "/") + "'\n")

            raw_ts = os.path.join(job_dir, "raw_all.ts")
            subprocess.run(
                [ff, "-y", "-f", "concat", "-safe", "0", "-i", c_txt, "-c", "copy", raw_ts],
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, creationflags=0x08000000, timeout=15
            )
            if not os.path.exists(raw_ts) or os.path.getsize(raw_ts) < 2048:
                return None, "Failed to assemble replay segments."

            probe_res = subprocess.run([ff, "-i", raw_ts], capture_output=True, text=True, creationflags=0x08000000, timeout=8)
            m_dur = re.search(r"Duration:\s*(\d+):(\d+):(\d+(?:\.\d+)?)", probe_res.stderr or "")
            vid_dur = 0.0
            if m_dur:
                vid_dur = int(m_dur.group(1)) * 3600 + int(m_dur.group(2)) * 60 + float(m_dur.group(3))
            actual_dur = min(float(clip_secs), vid_dur) if vid_dur > 0.5 else float(clip_secs)
            if actual_dur < 1.0:
                return None, "Clip too short — play for a few seconds and try again."

            os.makedirs(CLIPS_DIR, exist_ok=True)
            safe_g = re.sub(r"[^a-zA-Z0-9_-]+", "_", self.active_game_title or "Gameplay").strip("_")[:24] or "Gameplay"
            out_name = f"Clicky_{safe_g}_{time.strftime('%Y%m%d_%H%M%S')}.mp4"
            out_mp4 = os.path.join(CLIPS_DIR, out_name)

            seg_end_t = t_end if was_rec else ts_files[-1][0]
            has_audio = False
            wav_clip = os.path.join(job_dir, "clip_audio.wav")
            if audio_snap:
                try:
                    t_start = seg_end_t - actual_dur
                    total_frames = int(round(actual_dur * self.a_sr))
                    mix = np.zeros((total_frames, self.a_ch), dtype=np.int16)
                    last_end_idx = None
                    for c_start_t, fc, raw_b in audio_snap:
                        f32 = np.frombuffer(raw_b, dtype=np.float32)
                        if f32.size != fc * self.a_ch:
                            continue
                        c_arr = np.clip(f32.reshape(fc, self.a_ch) * 32767.0, -32767.0, 32767.0).astype(np.int16)
                        c_end_t = c_start_t + (fc / float(self.a_sr))
                        if c_end_t < t_start or c_start_t > seg_end_t:
                            continue
                        dst_idx = int(round((c_start_t - t_start) * self.a_sr))
                        if last_end_idx is not None and abs(dst_idx - last_end_idx) <= 2:
                            dst_idx = last_end_idx
                        src_idx = 0
                        if dst_idx < 0:
                            src_idx = -dst_idx
                            dst_idx = 0
                        take = min(fc - src_idx, total_frames - dst_idx)
                        if take > 0:
                            mix[dst_idx:dst_idx + take] = c_arr[src_idx:src_idx + take]
                            last_end_idx = dst_idx + take
                    if mic_snap:
                        mic_mix = np.zeros(total_frames, dtype=np.float32)
                        m_last = None
                        for mc_t, mfc, mraw in mic_snap:
                            mf32 = np.frombuffer(mraw, dtype=np.float32)
                            if mf32.size != mfc * self.mic_ch:
                                continue
                            mono = mf32.reshape(mfc, self.mic_ch).mean(axis=1)
                            if self.mic_sr != self.a_sr and len(mono) > 1:
                                out_len = max(1, int(round(len(mono) * (self.a_sr / float(self.mic_sr)))))
                                mono = np.interp(np.linspace(0, len(mono) - 1, out_len), np.arange(len(mono)), mono).astype(np.float32)
                            mdst = int(round((mc_t - t_start) * self.a_sr))
                            if m_last is not None and abs(mdst - m_last) <= 2:
                                mdst = m_last
                            msrc = 0
                            if mdst < 0:
                                msrc = -mdst
                                mdst = 0
                            mtake = min(len(mono) - msrc, total_frames - mdst)
                            if mtake > 0:
                                mic_mix[mdst:mdst + mtake] = mono[msrc:msrc + mtake]
                                m_last = mdst + mtake
                        comb = mix.astype(np.float32) + np.repeat(mic_mix[:, None], self.a_ch, axis=1) * (32767.0 * 0.85)
                        mix = np.clip(comb, -32767.0, 32767.0).astype(np.int16)
                    wav_write(wav_clip, self.a_sr, mix)
                    has_audio = True
                except Exception:
                    has_audio = False

            if crop_to_use is not None:
                cx, cy, cw, ch = crop_to_use
                v_args = self._enc_args(self.v_enc, cap_override="gdigrab", extra_vf=f"crop={cw}:{ch}:{cx}:{cy}")
            else:
                v_args = ["-c:v", "copy"]

            if has_audio:
                mux_cmd = (
                    [ff, "-y", "-fflags", "+genpts", "-sseof", f"-{actual_dur:.2f}", "-i", raw_ts, "-i", wav_clip, "-map", "0:v:0", "-map", "1:a:0"] +
                    v_args + ["-c:a", "aac", "-b:a", "192k", "-movflags", "+faststart", "-shortest", out_mp4]
                )
            else:
                mux_cmd = [ff, "-y", "-fflags", "+genpts", "-sseof", f"-{actual_dur:.2f}", "-i", raw_ts] + v_args + ["-movflags", "+faststart", out_mp4]

            subprocess.run(mux_cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, creationflags=0x08000000, timeout=30)
            if os.path.exists(out_mp4) and os.path.getsize(out_mp4) > 2048:
                return out_mp4, f"Clipped {int(round(actual_dur))}s! Saved {out_name}"
            return None, "Could not encode final MP4 clip."
        except Exception as ex:
            return None, f"Clip error: {ex}"
        finally:
            shutil.rmtree(job_dir, ignore_errors=True)
            self.clip_lock.release()


class ScreenLaserOverlay(QWidget):
    def __init__(self, orb):
        super().__init__()
        self.orb = orb
        self.setWindowFlags(Qt.WindowType.FramelessWindowHint | Qt.WindowType.WindowStaysOnTopHint | Qt.WindowType.Tool)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground)
        self.strokes = []
        self.drawing = False
        self._fade_tm = QTimer(self)
        self._fade_tm.timeout.connect(self._tick_fade)

    def toggle(self):
        if self.isVisible():
            self.hide()
            self._fade_tm.stop()
            return False
        geo = QGuiApplication.primaryScreen().geometry()
        self.setGeometry(geo)
        self.strokes.clear()
        self.show()
        self.raise_()
        self.activateWindow()
        self._fade_tm.start(30)
        return True

    def _tick_fade(self):
        now = time.time()
        fade_secs = max(0.8, float(getattr(self.orb, "mod_values", {}).get("Laser Trail Fade Duration", 2)))
        self.strokes = [(pt, t) for (pt, t) in self.strokes if (now - t) < fade_secs]
        self.update()

    def mousePressEvent(self, e):
        if e.button() == Qt.MouseButton.RightButton:
            self.toggle()
            return
        self.drawing = True
        self.strokes.append((e.position(), time.time()))

    def mouseMoveEvent(self, e):
        if self.drawing:
            self.strokes.append((e.position(), time.time()))

    def mouseReleaseEvent(self, e):
        self.drawing = False

    def keyPressEvent(self, e):
        if e.key() == Qt.Key.Key_Escape:
            self.toggle()

    def paintEvent(self, e):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.fillRect(self.rect(), QColor(0, 0, 0, 8))
        now = time.time()
        ac = QColor(getattr(self.orb, "custom_hex", "#7c5cff"))
        fade_secs = max(0.8, float(getattr(self.orb, "mod_values", {}).get("Laser Trail Fade Duration", 2)))
        pen_w = float(getattr(self.orb, "mod_values", {}).get("Screen Laser Pen Width", 5))
        for i in range(1, len(self.strokes)):
            p1, t1 = self.strokes[i - 1]
            p2, t2 = self.strokes[i]
            age = now - t2
            if abs(t2 - t1) < 0.18 and (p1 - p2).manhattanLength() < 90:
                alpha = max(0, min(255, int(255 * (1.0 - age / fade_secs))))
                c = QColor(ac.red(), ac.green(), ac.blue(), alpha)
                p.setPen(QPen(c, pen_w, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
                p.drawLine(p1, p2)


class FloatingSystemHud(QWidget):
    def __init__(self, orb):
        super().__init__()
        self.orb = orb
        self.setWindowFlags(Qt.WindowType.FramelessWindowHint | Qt.WindowType.WindowStaysOnTopHint | Qt.WindowType.Tool)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground)
        lay = QHBoxLayout(self)
        lay.setContentsMargins(0, 0, 0, 0)
        self.pill = QFrame()
        self.pill.setObjectName("hudPill")
        pl = QHBoxLayout(self.pill)
        pl.setContentsMargins(10, 4, 10, 4)
        self.lbl = QLabel("CPU --%  •  RAM --%  •  Ping --")
        pl.addWidget(self.lbl)
        lay.addWidget(self.pill)
        self._tm = QTimer(self)
        self._tm.timeout.connect(self._tick)
        self._tm.start(2500)

    def _tick(self):
        if not getattr(self.orb, "hud_enabled", False):
            self.hide()
            return
        pal = getattr(self.orb, "palette", DEFAULT_PALETTE)
        self.pill.setStyleSheet(f"QFrame#hudPill {{ background-color: {pal['bg_card']}; border: 1px solid {pal['accent']}; border-radius: 9px; }}")
        self.lbl.setStyleSheet(f"color: {pal['text_main']}; font-family: 'Segoe UI', sans-serif; font-size: 11px; font-weight: 700;")

        def _bg():
            c, r, p = get_live_telemetry()
            QTimer.singleShot(0, lambda: self._apply(c, r, p))

        threading.Thread(target=_bg, daemon=True).start()

    def _apply(self, c, r, p):
        if not getattr(self.orb, "hud_enabled", False):
            return
        self.lbl.setText(f"CPU {c}%  •  RAM {r}%  •  Ping {p}")
        self.adjustSize()
        self.move(max(8, self.orb.x() + (self.orb.width() - self.width()) // 2), self.orb.y() + self.orb.height() + 4)
        self.show()


class GlassReplyBubble(QWidget):
    def __init__(self, orb):
        super().__init__()
        self.orb = orb
        self.setWindowFlags(Qt.WindowType.FramelessWindowHint | Qt.WindowType.WindowStaysOnTopHint | Qt.WindowType.Tool)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground)
        lay = QHBoxLayout(self)
        lay.setContentsMargins(0, 0, 0, 0)
        self.card = QFrame()
        self.card.setObjectName("bubCard")
        cl = QVBoxLayout(self.card)
        cl.setContentsMargins(14, 10, 14, 10)
        self.lbl = QLabel("")
        self.lbl.setWordWrap(True)
        self.lbl.setMaximumWidth(350)
        cl.addWidget(self.lbl)
        lay.addWidget(self.card)
        self._hide_timer = QTimer(self)
        self._hide_timer.setSingleShot(True)
        self._hide_timer.timeout.connect(self.hide)

    def popup(self, msg, ms=5500):
        pal = getattr(self.orb, "palette", DEFAULT_PALETTE)
        self.card.setStyleSheet(f"QFrame#bubCard {{ background-color: {pal['bg_card']}; border: 1.5px solid {pal['accent']}; border-radius: 13px; }}")
        self.lbl.setStyleSheet(f"color: {pal['text_main']}; font-family: 'Segoe UI', sans-serif; font-size: 12px; font-weight: 600;")
        self.lbl.setText(str(msg))
        self.adjustSize()
        scr = QGuiApplication.screenAt(self.orb.geometry().center()) or QGuiApplication.primaryScreen()
        geo = scr.geometry()
        tx = min(geo.right() - self.width() - 12, max(geo.left() + 12, self.orb.x() + self.orb.width() + 8))
        ty = min(geo.bottom() - self.height() - 12, max(geo.top() + 12, self.orb.y()))
        self.move(tx, ty)
        self.show()
        self.raise_()
        self._hide_timer.start(ms)
# --- Playable Chess vs. Clicky AI ---
class ClickyChessDialog(QDialog):
    ai_move_ready = pyqtSignal(object)
    PIECE_UNI = {
        "wK": "♔", "wQ": "♕", "wR": "♖", "wB": "♗", "wN": "♘", "wP": "♙",
        "bK": "♚", "bQ": "♛", "bR": "♜", "bB": "♝", "bN": "♞", "bP": "♟",
    }
    PIECE_VAL = {"P": 100, "N": 320, "B": 330, "R": 500, "Q": 900, "K": 20000}

    def __init__(self, orb):
        super().__init__()
        self.orb = orb
        self.setWindowTitle("Clicky Chess")
        self.setFixedSize(500, 565)
        pal = getattr(orb, "palette", DEFAULT_PALETTE)
        self.setStyleSheet(
            f"QDialog {{ background-color: {pal['bg_main']}; color: {pal['text_main']}; }}"
            f"QLabel {{ color: {pal['text_main']}; font-family: 'Segoe UI', sans-serif; }}"
            f"QPushButton#actBtn {{ background-color: {pal['accent']}; color: #fff; border: none; border-radius: 9px; padding: 7px 14px; font-weight: 700; }}"
        )
        root = QVBoxLayout(self)
        root.setContentsMargins(18, 14, 18, 16)
        root.setSpacing(10)

        top = QHBoxLayout()
        self.status_lbl = QLabel("Your Turn (White)")
        self.status_lbl.setStyleSheet("font-size: 15px; font-weight: 800;")
        undo_b = QPushButton("Undo")
        undo_b.setObjectName("actBtn")
        undo_b.clicked.connect(self._undo_move)
        rst_b = QPushButton("New Game")
        rst_b.setObjectName("actBtn")
        rst_b.clicked.connect(self._reset_game)
        top.addWidget(self.status_lbl)
        top.addStretch()
        top.addWidget(undo_b)
        top.addWidget(rst_b)
        root.addLayout(top)

        grid_w = QWidget()
        grid = QGridLayout(grid_w)
        grid.setSpacing(0)
        grid.setContentsMargins(0, 0, 0, 0)
        self.sq_btns = [[None] * 8 for _ in range(8)]
        for r in range(8):
            for c in range(8):
                b = QPushButton("")
                b.setFixedSize(58, 58)
                b.setCursor(Qt.CursorShape.PointingHandCursor)
                b.clicked.connect(lambda _, rr=r, cc=c: self._on_sq(rr, cc))
                grid.addWidget(b, r, c)
                self.sq_btns[r][c] = b
        root.addWidget(grid_w, alignment=Qt.AlignmentFlag.AlignCenter)
        self.ai_move_ready.connect(self._apply_ai_move)
        self._reset_game()

    def _reset_game(self):
        self.board = [
            ["bR", "bN", "bB", "bQ", "bK", "bB", "bN", "bR"],
            ["bP"] * 8, [""] * 8, [""] * 8, [""] * 8, [""] * 8, ["wP"] * 8,
            ["wR", "wN", "wB", "wQ", "wK", "wB", "wN", "wR"],
        ]
        self.turn = "w"
        self.castling = {"wK": True, "wQ": True, "bK": True, "bQ": True}
        self.ep = None
        self.selected = None
        self.legal_targets = set()
        self.game_over = False
        self.ai_thinking = False
        self.history = []
        self.status_lbl.setText("Your Turn (White)")
        self._render()

    def _undo_move(self):
        if self.ai_thinking or not self.history:
            return
        self.board, self.turn, self.castling, self.ep = self.history.pop()
        self.selected = None
        self.legal_targets = set()
        self.game_over = False
        self.status_lbl.setText("Your Turn (White)")
        self._render()

    def _render(self):
        ac = getattr(self.orb, "custom_hex", "#7c5cff")
        for r in range(8):
            for c in range(8):
                b = self.sq_btns[r][c]
                p = self.board[r][c]
                b.setText(self.PIECE_UNI.get(p, ""))
                light = (r + c) % 2 == 0
                bg = "#cbd5e1" if light else "#475569"
                if self.selected == (r, c):
                    bg = ac
                elif (r, c) in self.legal_targets:
                    bg = "#34d399" if light else "#059669"
                fg = "#ffffff" if self.selected == (r, c) else ("#0f172a" if p.startswith("w") else "#09090b")
                b.setStyleSheet(f"QPushButton {{ background-color: {bg}; color: {fg}; border: none; font-size: 32px; font-weight: 600; }}")

    def _pseudo_moves(self, bd, color, castling, ep):
        moves = []
        enemy = "b" if color == "w" else "w"
        dr_p = -1 if color == "w" else 1
        st_r = 6 if color == "w" else 1
        for r in range(8):
            for c in range(8):
                p = bd[r][c]
                if not p or p[0] != color:
                    continue
                pt = p[1]
                if pt == "P":
                    nr = r + dr_p
                    if 0 <= nr < 8 and bd[nr][c] == "":
                        moves.append((r, c, nr, c))
                        if r == st_r and bd[r + 2 * dr_p][c] == "":
                            moves.append((r, c, r + 2 * dr_p, c))
                    for dc in (-1, 1):
                        nc = c + dc
                        if 0 <= nr < 8 and 0 <= nc < 8 and (bd[nr][nc].startswith(enemy) or ep == (nr, nc)):
                            moves.append((r, c, nr, nc))
                elif pt == "N":
                    for dr, dc in ((-2,-1),(-2,1),(-1,-2),(-1,2),(1,-2),(1,2),(2,-1),(2,1)):
                        nr, nc = r + dr, c + dc
                        if 0 <= nr < 8 and 0 <= nc < 8 and not bd[nr][nc].startswith(color):
                            moves.append((r, c, nr, nc))
                elif pt in ("B", "R", "Q"):
                    dirs = ([(-1,-1),(-1,1),(1,-1),(1,1)] if pt in ("B","Q") else []) + ([(-1,0),(1,0),(0,-1),(0,1)] if pt in ("R","Q") else [])
                    for dr, dc in dirs:
                        nr, nc = r + dr, c + dc
                        while 0 <= nr < 8 and 0 <= nc < 8:
                            if bd[nr][nc] == "":
                                moves.append((r, c, nr, nc))
                            elif bd[nr][nc].startswith(enemy):
                                moves.append((r, c, nr, nc))
                                break
                            else:
                                break
                            nr += dr
                            nc += dc
                elif pt == "K":
                    for dr in (-1, 0, 1):
                        for dc in (-1, 0, 1):
                            if (dr or dc) and 0 <= r + dr < 8 and 0 <= c + dc < 8 and not bd[r + dr][c + dc].startswith(color):
                                moves.append((r, c, r + dr, c + dc))
                    hr = 7 if color == "w" else 0
                    if r == hr and c == 4:
                        if castling.get(color + "K") and bd[hr][5] == "" and bd[hr][6] == "" and bd[hr][7] == color + "R":
                            if not self._sq_attacked(bd, hr, 4, enemy) and not self._sq_attacked(bd, hr, 5, enemy):
                                moves.append((hr, 4, hr, 6))
                        if castling.get(color + "Q") and bd[hr][3] == "" and bd[hr][2] == "" and bd[hr][1] == "" and bd[hr][0] == color + "R":
                            if not self._sq_attacked(bd, hr, 4, enemy) and not self._sq_attacked(bd, hr, 3, enemy):
                                moves.append((hr, 4, hr, 2))
        return moves

    def _sq_attacked(self, bd, tr, tc, by_c):
        for dr, dc in ((-2,-1),(-2,1),(-1,-2),(-1,2),(1,-2),(1,2),(2,-1),(2,1)):
            r, c = tr + dr, tc + dc
            if 0 <= r < 8 and 0 <= c < 8 and bd[r][c] == by_c + "N":
                return True
        for dr, dc in ((-1,-1),(-1,1),(1,-1),(1,1)):
            r, c = tr + dr, tc + dc
            while 0 <= r < 8 and 0 <= c < 8:
                if bd[r][c]:
                    if bd[r][c] in (by_c + "B", by_c + "Q"):
                        return True
                    break
                r += dr
                c += dc
        for dr, dc in ((-1,0),(1,0),(0,-1),(0,1)):
            r, c = tr + dr, tc + dc
            while 0 <= r < 8 and 0 <= c < 8:
                if bd[r][c]:
                    if bd[r][c] in (by_c + "R", by_c + "Q"):
                        return True
                    break
                r += dr
                c += dc
        pd = 1 if by_c == "w" else -1
        for dc in (-1, 1):
            r, c = tr + pd, tc + dc
            if 0 <= r < 8 and 0 <= c < 8 and bd[r][c] == by_c + "P":
                return True
        for dr in (-1, 0, 1):
            for dc in (-1, 0, 1):
                if (dr or dc) and 0 <= tr + dr < 8 and 0 <= tc + dc < 8 and bd[tr + dr][tc + dc] == by_c + "K":
                    return True
        return False

    def _in_check(self, bd, color):
        enemy = "b" if color == "w" else "w"
        for r in range(8):
            for c in range(8):
                if bd[r][c] == color + "K":
                    return self._sq_attacked(bd, r, c, enemy)
        return False

    def _make_move(self, bd, castling, ep, mv):
        r1, c1, r2, c2 = mv
        nb = [row[:] for row in bd]
        nc = dict(castling)
        p = nb[r1][c1]
        color = p[0]
        new_ep = None
        if p[1] == "P":
            if ep == (r2, c2) and nb[r2][c2] == "":
                nb[r1][c2] = ""
            if abs(r2 - r1) == 2:
                new_ep = ((r1 + r2) // 2, c1)
            if r2 in (0, 7):
                p = color + "Q"
        elif p[1] == "K":
            nc[color + "K"] = False
            nc[color + "Q"] = False
            if abs(c2 - c1) == 2:
                if c2 == 6:
                    nb[r1][5], nb[r1][7] = nb[r1][7], ""
                elif c2 == 2:
                    nb[r1][3], nb[r1][0] = nb[r1][0], ""
        for sq, flag in (((7, 0), "wQ"), ((7, 7), "wK"), ((0, 0), "bQ"), ((0, 7), "bK")):
            if (r1, c1) == sq or (r2, c2) == sq:
                nc[flag] = False
        nb[r2][c2], nb[r1][c1] = p, ""
        return nb, nc, new_ep

    def _legal_moves(self, bd, color, castling, ep):
        res = []
        for mv in self._pseudo_moves(bd, color, castling, ep):
            nb, _, _ = self._make_move(bd, castling, ep, mv)
            if not self._in_check(nb, color):
                res.append(mv)
        return res

    def _eval_board(self, bd):
        score = 0
        for r in range(8):
            for c in range(8):
                p = bd[r][c]
                if not p:
                    continue
                val = self.PIECE_VAL[p[1]] + int(((3.5 - abs(3.5 - r)) + (3.5 - abs(3.5 - c))) * 4)
                score += val if p[0] == "b" else -val
        return score

    def _minimax(self, bd, castling, ep, depth, alpha, beta, maximizing):
        color = "b" if maximizing else "w"
        moves = self._legal_moves(bd, color, castling, ep)
        if not moves:
            if self._in_check(bd, color):
                return (-99999 - depth if maximizing else 99999 + depth), None
            return 0, None
        if depth == 0:
            return self._eval_board(bd), None
        moves.sort(key=lambda m: 1 if bd[m[2]][m[3]] else 0, reverse=True)
        best_mv = moves[0]
        if maximizing:
            best_v = -10**9
            for mv in moves:
                nb, nc, nep = self._make_move(bd, castling, ep, mv)
                v, _ = self._minimax(nb, nc, nep, depth - 1, alpha, beta, False)
                if v > best_v:
                    best_v, best_mv = v, mv
                alpha = max(alpha, v)
                if beta <= alpha:
                    break
            return best_v, best_mv
        best_v = 10**9
        for mv in moves:
            nb, nc, nep = self._make_move(bd, castling, ep, mv)
            v, _ = self._minimax(nb, nc, nep, depth - 1, alpha, beta, True)
            if v < best_v:
                best_v, best_mv = v, mv
            beta = min(beta, v)
            if beta <= alpha:
                break
        return best_v, best_mv

    def _on_sq(self, r, c):
        if self.game_over or self.ai_thinking or self.turn != "w":
            return
        if self.selected and (r, c) in self.legal_targets:
            self.history.append(([row[:] for row in self.board], self.turn, dict(self.castling), self.ep))
            self.board, self.castling, self.ep = self._make_move(self.board, self.castling, self.ep, (self.selected[0], self.selected[1], r, c))
            self.selected = None
            self.legal_targets = set()
            if not self._legal_moves(self.board, "b", self.castling, self.ep):
                self.game_over = True
                if self._in_check(self.board, "b"):
                    self.status_lbl.setText("Checkmate! You Win!")
                    self.orb.signals.show_note.emit("Checkmate! You beat Clicky!")
                else:
                    self.status_lbl.setText("Stalemate! Draw.")
                self._render()
                return
            self.turn = "b"
            self.ai_thinking = True
            self.status_lbl.setText("Clicky is thinking...")
            self._render()
            bd_c = [row[:] for row in self.board]
            cst_c = dict(self.castling)
            ep_c = self.ep
            depth = max(1, min(3, int(getattr(self.orb, "mod_values", {}).get("Chess AI Lookahead Depth", 2))))
            threading.Thread(
                target=lambda: self.ai_move_ready.emit(self._minimax(bd_c, cst_c, ep_c, depth, -10**9, 10**9, True)[1]),
                daemon=True
            ).start()
            return
        if self.board[r][c].startswith("w"):
            self.selected = (r, c)
            self.legal_targets = {(m[2], m[3]) for m in self._legal_moves(self.board, "w", self.castling, self.ep) if m[0] == r and m[1] == c}
        else:
            self.selected = None
            self.legal_targets = set()
        self._render()

    def _apply_ai_move(self, mv):
        self.ai_thinking = False
        if mv:
            self.board, self.castling, self.ep = self._make_move(self.board, self.castling, self.ep, mv)
        self.turn = "w"
        if not self._legal_moves(self.board, "w", self.castling, self.ep):
            self.game_over = True
            self.status_lbl.setText("Checkmate! Clicky Wins!" if self._in_check(self.board, "w") else "Stalemate! Draw.")
        else:
            self.status_lbl.setText("Your Turn (White)" + (" (Check!)" if self._in_check(self.board, "w") else ""))
        self._render()


# --- Canonical Orb Throw & 4-Wall Bounce Physics ---
def _attach_orb_bounce_physics(orb):
    if getattr(orb, "_bounce_hooked", False):
        return
    orb._bounce_hooked = True
    orb.bounce_enabled = bool(getattr(orb, "bounce_enabled", True))
    orb._bouncing = False
    orb._dragging = False
    orb._vx = 0.0
    orb._vy = 0.0
    orb._drag_hist = []

    raw_move = orb.move
    orb._raw_move = raw_move

    def _guarded_move(*args):
        if getattr(orb, "_bouncing", False):
            return
        raw_move(*args)

    orb.move = _guarded_move
    orig_press, orig_move, orig_release = orb.mousePressEvent, orb.mouseMoveEvent, orb.mouseReleaseEvent

    def _b_press(e):
        try:
            if e.button() == Qt.MouseButton.LeftButton:
                orb._dragging = True
                orb._bouncing = False
                orb._vx = 0.0
                orb._vy = 0.0
                gp = e.globalPosition() if hasattr(e, "globalPosition") else e.globalPos()
                orb._drag_hist = [(float(gp.x()), float(gp.y()), time.time())]
        except Exception:
            pass
        orig_press(e)

    def _b_move(e):
        try:
            if e.buttons() & Qt.MouseButton.LeftButton:
                gp = e.globalPosition() if hasattr(e, "globalPosition") else e.globalPos()
                orb._drag_hist.append((float(gp.x()), float(gp.y()), time.time()))
                if len(orb._drag_hist) > 6:
                    orb._drag_hist.pop(0)
        except Exception:
            pass
        orig_move(e)

    def _b_release(e):
        orb._dragging = False
        orig_release(e)
        try:
            if getattr(orb, "bounce_enabled", True) and len(orb._drag_hist) >= 2:
                x0, y0, t0 = orb._drag_hist[0]
                x1, y1, t1 = orb._drag_hist[-1]
                dt = max(0.016, t1 - t0)
                vx = (x1 - x0) / dt * 0.026
                vy = (y1 - y0) / dt * 0.026
                if (vx * vx + vy * vy) > 10.0:
                    orb.target_pt = None
                    orb._vx = max(-72.0, min(72.0, vx))
                    orb._vy = max(-72.0, min(72.0, vy))
                    orb._bouncing = True
                    play_clicky_sfx("boing", orb)
        except Exception:
            pass

    orb.mousePressEvent = _b_press
    orb.mouseMoveEvent = _b_move
    orb.mouseReleaseEvent = _b_release

    def _launch_random_bounce():
        orb.target_pt = None
        orb._vx = random.choice([-48.0, -34.0, 34.0, 48.0])
        orb._vy = -42.0
        orb._bouncing = True
        play_clicky_sfx("boing", orb)

    orb.launch_bounce = _launch_random_bounce

    def _physics_tick():
        try:
            if not getattr(orb, "_bouncing", False):
                return
            scr = QGuiApplication.screenAt(orb.geometry().center()) or QGuiApplication.primaryScreen()
            avail = scr.availableGeometry()
            elast = max(0.45, min(0.95, float(getattr(orb, "mod_values", {}).get("Orb Bounce Gravity", 78)) / 100.0))
            orb._vy += 1.45
            orb._vx *= 0.992
            orb._vy *= 0.992
            nx = orb.x() + orb._vx
            ny = orb.y() + orb._vy
            min_x, max_x = float(avail.x()), float(avail.x() + avail.width() - orb.width())
            min_y, max_y = float(avail.y()), float(avail.y() + avail.height() - orb.height())
            bounced = False
            if nx <= min_x:
                nx = min_x; orb._vx = abs(orb._vx) * elast; bounced = True
            elif nx >= max_x:
                nx = max_x; orb._vx = -abs(orb._vx) * elast; bounced = True
            if ny <= min_y:
                ny = min_y; orb._vy = abs(orb._vy) * elast; bounced = True
            elif ny >= max_y:
                ny = max_y; orb._vy = -abs(orb._vy) * elast; orb._vx *= 0.92; bounced = True
            if bounced and (abs(orb._vx) > 4.5 or abs(orb._vy) > 4.5):
                play_clicky_sfx("boing", orb)
            orb.cur_x = float(nx)
            orb.cur_y = float(ny)
            raw_move(int(nx), int(ny))
            if abs(orb._vx) < 0.8 and abs(orb._vy) < 1.2 and abs(ny - max_y) < 3.0:
                orb._bouncing = False
                orb._bounce_cooldown_until = time.time() + 1.1
        except Exception:
            orb._bouncing = False

    orb._phys_timer = QTimer(orb)
    orb._phys_timer.timeout.connect(_physics_tick)
    orb._phys_timer.start(16)


# --- Orb Customization, Executor & Push-to-Talk ---
class ClickyClipEditorDialog(QDialog):
    frame_ready = pyqtSignal(object)
    export_done = pyqtSignal(bool, str)

    def __init__(self, orb):
        super().__init__()
        self.orb = orb
        self.setWindowTitle("Clicky Clip Editor")
        self.resize(740, 620)
        pal = getattr(orb, "palette", DEFAULT_PALETTE)
        self.setStyleSheet(
            f"QDialog {{ background-color: {pal['bg_main']}; color: {pal['text_main']}; }}"
            f"QLabel {{ color: {pal['text_main']}; font-family: 'Segoe UI', sans-serif; font-size: 12px; }}"
            f"QComboBox, QLineEdit {{ background-color: {pal['bg_card']}; color: {pal['text_main']}; border: 1px solid {pal['border']}; border-radius: 9px; padding: 6px 10px; }}"
            f"QPushButton#actBtn {{ background-color: {pal['accent']}; color: #fff; border: none; border-radius: 9px; padding: 8px 14px; font-weight: 700; }}"
            f"QPushButton#subBtn {{ background-color: {pal['bg_card']}; color: {pal['text_main']}; border: 1px solid {pal['border']}; border-radius: 9px; padding: 7px 12px; font-weight: 600; }}"
        )
        self.cur_path = None
        self.dur_s = 30.0
        self.has_audio = True
        self._scrub_timer = QTimer(self)
        self._scrub_timer.setSingleShot(True)
        self._scrub_timer.timeout.connect(self._fetch_preview)
        self._pending_sec = 0.0

        root = QVBoxLayout(self)
        root.setContentsMargins(18, 16, 18, 16)
        root.setSpacing(10)

        top = QHBoxLayout()
        self.clip_cb = QComboBox()
        self.clip_cb.currentIndexChanged.connect(self._on_clip_pick)
        browse_b = QPushButton("Browse MP4...")
        browse_b.setObjectName("subBtn")
        browse_b.clicked.connect(self._browse_mp4)
        ref_b = QPushButton("Refresh")
        ref_b.setObjectName("subBtn")
        ref_b.clicked.connect(self._reload_clips)
        play_b = QPushButton("Play Clip")
        play_b.setObjectName("subBtn")
        play_b.clicked.connect(lambda: os.startfile(self.cur_path) if self.cur_path and os.path.exists(self.cur_path) else None)
        top.addWidget(self.clip_cb, 1)
        top.addWidget(browse_b)
        top.addWidget(ref_b)
        top.addWidget(play_b)
        root.addLayout(top)

        self.preview_lbl = QLabel("No clip loaded yet — save a clip with Alt+G or click Browse MP4.")
        self.preview_lbl.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.preview_lbl.setFixedHeight(330)
        self.preview_lbl.setStyleSheet(f"background-color: #05060b; border: 1px solid {pal['border']}; border-radius: 12px; color: #94a3b8;")
        root.addWidget(self.preview_lbl)

        self.info_lbl = QLabel("Start: 0.0s  |  End: 0.0s  |  Trimmed Length: 0.0s")
        self.info_lbl.setStyleSheet("font-weight: 700; font-size: 13px;")
        root.addWidget(self.info_lbl)

        r_start = QHBoxLayout()
        r_start.addWidget(QLabel("Start:"))
        self.sl_start = QSlider(Qt.Orientation.Horizontal)
        self.sl_start.valueChanged.connect(lambda v: self._on_slider(True, v))
        r_start.addWidget(self.sl_start, 1)
        root.addLayout(r_start)

        r_end = QHBoxLayout()
        r_end.addWidget(QLabel("End:  "))
        self.sl_end = QSlider(Qt.Orientation.Horizontal)
        self.sl_end.valueChanged.connect(lambda v: self._on_slider(False, v))
        r_end.addWidget(self.sl_end, 1)
        root.addLayout(r_end)

        opts = QHBoxLayout()
        opts.addWidget(QLabel("Preset:"))
        self.preset_cb = QComboBox()
        self.preset_cb.addItems(["Fast Trim (Lossless)", "Discord Ready (< 10 MB)", "TikTok / Shorts (9:16)", "High Quality MP4"])
        opts.addWidget(self.preset_cb)

        opts.addWidget(QLabel("Speed:"))
        self.spd_cb = QComboBox()
        self.spd_cb.addItems(["1.0x", "0.5x", "1.5x", "2.0x"])
        opts.addWidget(self.spd_cb)

        opts.addWidget(QLabel("Audio:"))
        self.aud_cb = QComboBox()
        self.aud_cb.addItems(["100%", "150%", "200%", "Mute"])
        opts.addWidget(self.aud_cb)
        root.addLayout(opts)

        btm = QHBoxLayout()
        self.status_lbl = QLabel("")
        self.status_lbl.setStyleSheet("color: #94a3b8;")
        self.exp_btn = QPushButton("Export Edited Clip")
        self.exp_btn.setObjectName("actBtn")
        self.exp_btn.clicked.connect(self._export_clip)
        del_b = QPushButton("Delete Original")
        del_b.setObjectName("subBtn")
        del_b.clicked.connect(self._delete_clip)
        open_b = QPushButton("Open Folder")
        open_b.setObjectName("subBtn")
        open_b.clicked.connect(lambda: (os.makedirs(CLIPS_DIR, exist_ok=True), os.startfile(CLIPS_DIR)))
        btm.addWidget(self.status_lbl, 1)
        btm.addWidget(open_b)
        btm.addWidget(del_b)
        btm.addWidget(self.exp_btn)
        root.addLayout(btm)

        self.frame_ready.connect(self._apply_preview)
        self.export_done.connect(self._on_export_done)
        self._reload_clips()

    def _ff(self):
        return self.orb.replay_mgr._get_ffmpeg()

    def _reload_clips(self):
        self.clip_cb.blockSignals(True)
        self.clip_cb.clear()
        os.makedirs(CLIPS_DIR, exist_ok=True)
        files = []
        for fn in os.listdir(CLIPS_DIR):
            if fn.lower().endswith((".mp4", ".mkv", ".mov")):
                fp = os.path.join(CLIPS_DIR, fn)
                files.append((os.path.getmtime(fp), fn, fp))
        files.sort(reverse=True)
        for _, fn, fp in files:
            self.clip_cb.addItem(fn, fp)
        self.clip_cb.blockSignals(False)
        if files:
            self._load_video(files[0][2])
        else:
            self.cur_path = None
            self.preview_lbl.setPixmap(QPixmap())
            self.preview_lbl.setText("No clips in Videos\\Clicky Clips yet — record one with Alt+G or click Browse MP4.")

    def _browse_mp4(self):
        p, _ = QFileDialog.getOpenFileName(self, "Choose Video Clip", CLIPS_DIR, "Video Files (*.mp4 *.mkv *.mov)")
        if p:
            self.clip_cb.blockSignals(True)
            self.clip_cb.insertItem(0, os.path.basename(p), p)
            self.clip_cb.setCurrentIndex(0)
            self.clip_cb.blockSignals(False)
            self._load_video(p)

    def _on_clip_pick(self, idx):
        p = self.clip_cb.itemData(idx)
        if p and os.path.exists(p):
            self._load_video(p)

    def _load_video(self, path):
        self.cur_path = path
        try:
            info = subprocess.run([self._ff(), "-i", path], capture_output=True, text=True, creationflags=0x08000000, timeout=6).stderr or ""
            m = re.search(r"Duration:\s*(\d+):(\d+):(\d+(?:\.\d+)?)", info)
            self.dur_s = max(1.0, (int(m.group(1))*3600 + int(m.group(2))*60 + float(m.group(3))) if m else 30.0)
            self.has_audio = ("Audio:" in info)
        except Exception:
            self.dur_s = 30.0
            self.has_audio = True
        ticks = max(10, int(round(self.dur_s * 10)))
        self.sl_start.blockSignals(True)
        self.sl_end.blockSignals(True)
        self.sl_start.setRange(0, ticks - 5)
        self.sl_end.setRange(5, ticks)
        self.sl_start.setValue(0)
        self.sl_end.setValue(ticks)
        self.sl_start.blockSignals(False)
        self.sl_end.blockSignals(False)
        self._update_labels()
        self._pending_sec = 0.0
        self._fetch_preview()

    def _on_slider(self, is_start, val):
        if is_start and val >= self.sl_end.value() - 5:
            self.sl_end.blockSignals(True)
            self.sl_end.setValue(min(self.sl_end.maximum(), val + 5))
            self.sl_end.blockSignals(False)
        elif not is_start and val <= self.sl_start.value() + 5:
            self.sl_start.blockSignals(True)
            self.sl_start.setValue(max(0, val - 5))
            self.sl_start.blockSignals(False)
        self._update_labels()
        self._pending_sec = val / 10.0
        self._scrub_timer.start(85)

    def _update_labels(self):
        s, e = self.sl_start.value() / 10.0, self.sl_end.value() / 10.0
        self.info_lbl.setText(f"Start: {s:.1f}s   |   End: {e:.1f}s   |   Trimmed Length: {max(0.5, e - s):.1f}s")

    def _fetch_preview(self):
        if not self.cur_path or not os.path.exists(self.cur_path):
            return
        p, sec = self.cur_path, self._pending_sec
        def _w():
            try:
                res = subprocess.run(
                    [self._ff(), "-y", "-ss", f"{sec:.2f}", "-i", p, "-vframes", "1", "-vf", "scale=680:-1", "-f", "image2pipe", "-vcodec", "png", "-"],
                    stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, creationflags=0x08000000, timeout=5
                )
                if res.stdout:
                    pix = QPixmap()
                    pix.loadFromData(res.stdout, "PNG")
                    if not pix.isNull():
                        self.frame_ready.emit(pix)
            except Exception:
                pass
        threading.Thread(target=_w, daemon=True).start()

    def _apply_preview(self, pix):
        self.preview_lbl.setPixmap(pix.scaled(self.preview_lbl.size(), Qt.AspectRatioMode.KeepAspectRatio, Qt.TransformationMode.SmoothTransformation))

    def _delete_clip(self):
        if self.cur_path and os.path.exists(self.cur_path):
            try:
                os.remove(self.cur_path)
                self.status_lbl.setText("Deleted clip.")
                self._reload_clips()
            except Exception as ex:
                self.status_lbl.setText(f"Delete failed: {ex}")

    def _export_clip(self):
        if not self.cur_path or not os.path.exists(self.cur_path):
            return
        s = self.sl_start.value() / 10.0
        e = self.sl_end.value() / 10.0
        dur = max(0.5, e - s)
        preset = self.preset_cb.currentText()
        spd = float(self.spd_cb.currentText().rstrip("x"))
        aud_mode = self.aud_cb.currentText()
        inp = self.cur_path
        stem = os.path.splitext(os.path.basename(inp))[0]
        os.makedirs(CLIPS_DIR, exist_ok=True)
        out_p = os.path.join(CLIPS_DIR, f"Edited_{stem}_{int(time.time())%10000}.mp4")

        self.exp_btn.setEnabled(False)
        self.status_lbl.setText("Exporting edited clip...")

        def _do_exp():
            try:
                ff = self._ff()
                if preset == "Fast Trim (Lossless)" and spd == 1.0 and aud_mode == "100%":
                    cmd = [ff, "-y", "-ss", f"{s:.2f}", "-i", inp, "-t", f"{dur:.2f}", "-c", "copy", "-movflags", "+faststart", out_p]
                else:
                    if preset == "TikTok / Shorts (9:16)":
                        pts_pre = f"setpts={1.0/spd:.4f}*PTS," if spd != 1.0 else ""
                        vf_str = f"{pts_pre}split=2[m][b];[b]scale=1080:1920:force_original_aspect_ratio=increase,crop=1080:1920,gblur=sigma=24[bg];[m]scale=1080:-2[fg];[bg][fg]overlay=(W-w)/2:(H-h)/2,format=yuv420p"
                    else:
                        vf_parts = ["scale=trunc(iw/2)*2:trunc(ih/2)*2", "format=yuv420p"]
                        if spd != 1.0:
                            vf_parts.insert(0, f"setpts={1.0/spd:.4f}*PTS")
                        vf_str = ",".join(vf_parts)
                    af_parts = []
                    if spd != 1.0:
                        af_parts.append(f"atempo={spd}")
                    if aud_mode == "150%":
                        af_parts.append("volume=1.5")
                    elif aud_mode == "200%":
                        af_parts.append("volume=2.0")

                    enc = getattr(self.orb.replay_mgr, "v_enc", "libx264")
                    if preset == "Discord Ready (< 10 MB)":
                        out_dur = max(0.5, dur / spd)
                        tot_kbps = int((9.0 * 8192) / out_dur)
                        v_kbps = max(250, min(8000, tot_kbps - 128))
                        v_args = ["-c:v", enc, "-b:v", f"{v_kbps}k", "-maxrate", f"{int(v_kbps*1.3)}k", "-bufsize", f"{v_kbps*2}k"]
                        a_br = "128k"
                    else:
                        v_args = ["-c:v", enc, "-preset", "p1" if enc == "h264_nvenc" else "ultrafast"]
                        a_br = "192k"

                    cmd = [ff, "-y", "-ss", f"{s:.2f}", "-i", inp, "-t", f"{dur:.2f}", "-vf", vf_str] + v_args
                    if aud_mode == "Mute" or not self.has_audio:
                        cmd += ["-an"]
                    else:
                        if af_parts:
                            cmd += ["-af", ",".join(af_parts)]
                        cmd += ["-c:a", "aac", "-b:a", a_br]
                    cmd += ["-movflags", "+faststart", out_p]

                subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, creationflags=0x08000000, timeout=120)
                if os.path.exists(out_p) and os.path.getsize(out_p) > 2048:
                    self.export_done.emit(True, out_p)
                else:
                    self.export_done.emit(False, "FFmpeg export failed.")
            except Exception as ex:
                self.export_done.emit(False, str(ex))

        threading.Thread(target=_do_exp, daemon=True).start()

    def _on_export_done(self, ok, msg):
        self.exp_btn.setEnabled(True)
        if ok:
            play_clicky_sfx("done", self.orb)
            sz_mb = os.path.getsize(msg) / (1024 * 1024)
            self.status_lbl.setText(f"Saved {os.path.basename(msg)} ({sz_mb:.1f} MB)!")
            self.orb.signals.show_note.emit(f"Exported {os.path.basename(msg)} ({sz_mb:.1f} MB)!")
            self._reload_clips()
        else:
            self.status_lbl.setText(f"Error: {msg}")


def init_soundboard():
    os.makedirs(SOUNDBOARD_DIR, exist_ok=True)
    if any(f.lower().endswith((".wav", ".mp3")) for f in os.listdir(SOUNDBOARD_DIR)):
        return
    sr = 22050
    try:
        t = np.linspace(0, 0.42, int(sr * 0.42), False)
        saw = sum((1.0 / k) * np.sin(2 * np.pi * 440.0 * k * t) for k in range(1, 7))
        saw2 = sum((1.0 / k) * np.sin(2 * np.pi * 446.0 * k * t) for k in range(1, 7))
        env = np.minimum(1.0, t * 40.0) * np.minimum(1.0, (0.42 - t) * 25.0)
        wav_write(os.path.join(SOUNDBOARD_DIR, "airhorn.wav"), sr, np.clip((saw + saw2) * env * 5000.0, -32767, 32767).astype(np.int16))
        tb = np.linspace(0, 0.55, int(sr * 0.55), False)
        freq = 130.0 * np.exp(-5.0 * tb) + 34.0
        ph = 2 * np.pi * np.cumsum(freq) / sr
        eb = np.exp(-4.5 * tb)
        wav_write(os.path.join(SOUNDBOARD_DIR, "boom.wav"), sr, np.clip(np.tanh(np.sin(ph) * 2.2) * eb * 26000.0, -32767, 32767).astype(np.int16))
        segs = []
        for fn in (523.25, 659.25, 783.99, 1046.50):
            tn = np.linspace(0, 0.085, int(sr * 0.085), False)
            segs.append(np.sin(2 * np.pi * fn * tn) * np.hanning(len(tn)) * 0.4)
        wav_write(os.path.join(SOUNDBOARD_DIR, "levelup.wav"), sr, np.clip(np.concatenate(segs) * 30000.0, -32767, 32767).astype(np.int16))
        tr = np.linspace(0, 0.12, int(sr * 0.12), False)
        hit = (np.sin(2 * np.pi * 180.0 * tr) + np.random.uniform(-0.4, 0.4, len(tr))) * np.exp(-22.0 * tr)
        sil = np.zeros(int(sr * 0.05))
        cym = np.random.uniform(-0.5, 0.5, int(sr * 0.35)) * np.exp(-7.0 * np.linspace(0, 0.35, int(sr * 0.35)))
        wav_write(os.path.join(SOUNDBOARD_DIR, "rimshot.wav"), sr, np.clip(np.concatenate([hit, sil, hit, sil, cym]) * 24000.0, -32767, 32767).astype(np.int16))
    except Exception:
        pass


def play_soundboard(query):
    init_soundboard()
    q = re.sub(r"^(play|soundboard|sfx|sound)\s+", "", query.lower().strip(" ?!.")).strip()
    files = [fn for fn in os.listdir(SOUNDBOARD_DIR) if fn.lower().endswith((".wav", ".mp3"))]
    if not files:
        return None
    best, best_sc = None, 0.0
    for fn in files:
        stem = os.path.splitext(fn)[0].lower()
        sc = difflib.SequenceMatcher(None, q, stem).ratio()
        if q == stem or q in stem or stem in q:
            sc += 0.8
        if sc >= 0.65 and sc > best_sc:
            best_sc, best = sc, fn
    if not best:
        return None
    fp = os.path.abspath(os.path.join(SOUNDBOARD_DIR, best))
    if best.lower().endswith(".wav"):
        winsound.PlaySound(fp, winsound.SND_FILENAME | winsound.SND_ASYNC)
    else:
        threading.Thread(target=lambda: _play_mp3_winmm(fp), daemon=True).start()
    return os.path.splitext(best)[0]


class ClipSavedToast(QWidget):
    def __init__(self, orb):
        super().__init__()
        self.orb = orb
        self.setWindowFlags(
            Qt.WindowType.FramelessWindowHint | Qt.WindowType.WindowStaysOnTopHint |
            Qt.WindowType.Tool | Qt.WindowType.WindowTransparentForInput | Qt.WindowType.WindowDoesNotAcceptFocus
        )
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground)
        lay = QHBoxLayout(self)
        lay.setContentsMargins(0, 0, 0, 0)
        self.box = QFrame()
        self.box.setObjectName("toastBox")
        bl = QHBoxLayout(self.box)
        bl.setContentsMargins(16, 10, 16, 10)
        self.lbl = QLabel("CLIP SAVED")
        bl.addWidget(self.lbl)
        lay.addWidget(self.box)
        self._tm = QTimer(self)
        self._tm.setSingleShot(True)
        self._tm.timeout.connect(self.hide)

    def show_toast(self, text):
        pal = getattr(self.orb, "palette", DEFAULT_PALETTE)
        self.box.setStyleSheet(f"QFrame#toastBox {{ background-color: {pal['bg_card']}; border: 2px solid #10b981; border-radius: 12px; }}")
        self.lbl.setStyleSheet("color: #ecfdf5; font-family: 'Segoe UI', sans-serif; font-size: 13px; font-weight: 800;")
        self.lbl.setText(f"CLIP SAVED ✓   {text}")
        self.adjustSize()
        geo = QGuiApplication.primaryScreen().availableGeometry()
        self.move(geo.right() - self.width() - 22, geo.top() + 22)
        self.show()
        self.raise_()
        self._tm.start(3600)


class FpsCrosshairOverlay(QWidget):
    def __init__(self, orb):
        super().__init__()
        self.orb = orb
        self.setWindowFlags(
            Qt.WindowType.FramelessWindowHint | Qt.WindowType.WindowStaysOnTopHint |
            Qt.WindowType.Tool | Qt.WindowType.WindowTransparentForInput | Qt.WindowType.WindowDoesNotAcceptFocus
        )
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground)
        self.resize(64, 64)

    def sync_state(self):
        if getattr(self.orb, "crosshair_enabled", False):
            scr = QGuiApplication.primaryScreen().geometry()
            self.move(scr.x() + (scr.width() - self.width()) // 2, scr.y() + (scr.height() - self.height()) // 2)
            self.show()
            self.raise_()
            self.update()
        else:
            self.hide()

    def paintEvent(self, e):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        cx, cy = self.width() / 2.0, self.height() / 2.0
        sz = max(2.0, min(20.0, float(getattr(self.orb, "mod_values", {}).get("FPS Crosshair Reticle", 6))))
        ac = QColor(getattr(self.orb, "custom_hex", "#7c5cff"))
        for col, w in ((QColor(0, 0, 0, 220), 3.4), (ac, 1.8)):
            p.setPen(QPen(col, w))
            p.drawLine(QPointF(cx - sz - 3, cy), QPointF(cx - 2, cy))
            p.drawLine(QPointF(cx + 2, cy), QPointF(cx + sz + 3, cy))
            p.drawLine(QPointF(cx, cy - sz - 3), QPointF(cx, cy - 2))
            p.drawLine(QPointF(cx, cy + 2), QPointF(cx, cy + sz + 3))
        p.setBrush(QBrush(QColor(255, 255, 255, 240)))
        p.setPen(Qt.PenStyle.NoPen)
        p.drawEllipse(QPointF(cx, cy), 1.6, 1.6)


class ClipboardHistoryPopup(QWidget):
    def __init__(self, orb):
        super().__init__()
        self.orb = orb
        self.setWindowFlags(Qt.WindowType.FramelessWindowHint | Qt.WindowType.WindowStaysOnTopHint | Qt.WindowType.Tool)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground)
        self.resize(460, 340)
        lay = QVBoxLayout(self)
        lay.setContentsMargins(0, 0, 0, 0)
        self.card = QFrame()
        self.card.setObjectName("clipVaultBox")
        cl = QVBoxLayout(self.card)
        cl.setContentsMargins(14, 12, 14, 12)
        hdr = QHBoxLayout()
        self.hdr_lbl = QLabel("Clipboard History Vault (Click to Copy)")
        cls_b = QPushButton("✕")
        cls_b.setFixedSize(24, 24)
        cls_b.clicked.connect(self.hide)
        hdr.addWidget(self.hdr_lbl)
        hdr.addStretch()
        hdr.addWidget(cls_b)
        cl.addLayout(hdr)
        self.lst = QListWidget()
        self.lst.itemClicked.connect(self._pick)
        cl.addWidget(self.lst)
        lay.addWidget(self.card)

    def _pick(self, item):
        txt = item.data(Qt.ItemDataRole.UserRole)
        if txt:
            QApplication.clipboard().setText(txt)
            self.orb.signals.show_note.emit("Copied back to clipboard!")
        self.hide()

    def toggle_open(self):
        if self.isVisible():
            self.hide()
            return
        pal = getattr(self.orb, "palette", DEFAULT_PALETTE)
        self.card.setStyleSheet(f"QFrame#clipVaultBox {{ background-color: {pal['bg_card']}; border: 2px solid {pal['accent']}; border-radius: 14px; }}")
        self.hdr_lbl.setStyleSheet(f"color: {pal['text_main']}; font-weight: 800; font-size: 13px;")
        self.lst.setStyleSheet(f"background-color: {pal['bg_main']}; color: {pal['text_main']}; border: 1px solid {pal['border']}; border-radius: 10px; font-size: 12px;")
        self.lst.clear()
        from PyQt6.QtWidgets import QListWidgetItem
        for txt in getattr(self.orb, "clip_history", []):
            it = QListWidgetItem(" ".join(txt.splitlines())[:75])
            it.setData(Qt.ItemDataRole.UserRole, txt)
            self.lst.addItem(it)
        if self.lst.count() == 0:
            self.lst.addItem("(Copy some text first — history appears here automatically)")
        cpos = QCursor.pos()
        scr = QGuiApplication.primaryScreen().availableGeometry()
        self.move(min(scr.right() - self.width() - 12, max(scr.left() + 12, cpos.x())), min(scr.bottom() - self.height() - 12, max(scr.top() + 12, cpos.y())))
        self.show()
        self.raise_()
        self.activateWindow()


class WelcomeWizardDialog(QDialog):
    def __init__(self, studio):
        super().__init__(studio)
        self.studio = studio
        self.orb = studio.orb
        self.setWindowTitle("Welcome to Clicky v8.0")
        self.setFixedSize(560, 410)
        pal = studio.palette
        self.setStyleSheet(
            f"QDialog {{ background-color: {pal['bg_main']}; color: {pal['text_main']}; }}"
            f"QLabel {{ color: {pal['text_main']}; font-family: 'Segoe UI', sans-serif; }}"
            f"QLineEdit, QComboBox {{ background-color: {pal['bg_card']}; color: {pal['text_main']}; border: 1px solid {pal['border']}; border-radius: 10px; padding: 9px 12px; }}"
            f"QPushButton#pri {{ background-color: {pal['accent']}; color: #fff; border: none; border-radius: 10px; padding: 9px 16px; font-weight: 700; }}"
            f"QPushButton#sec {{ background-color: {pal['bg_card']}; color: {pal['text_main']}; border: 1px solid {pal['border']}; border-radius: 10px; padding: 8px 14px; font-weight: 600; }}"
        )
        root = QVBoxLayout(self)
        root.setContentsMargins(24, 22, 24, 20)
        root.setSpacing(12)
        self.pages = QStackedWidget()

        w1 = QWidget()
        l1 = QVBoxLayout(w1)
        t1 = QLabel("Step 1 of 3  •  Meet Your AI Companion")
        t1.setStyleSheet("font-size: 20px; font-weight: 800;")
        s1 = QLabel("Pick a name and voice for Clicky (you can say 'Hey [Name]' anytime).")
        s1.setStyleSheet("color: #94a3b8;")
        l1.addWidget(t1)
        l1.addWidget(s1)
        l1.addSpacing(8)
        self.w_name = QLineEdit(getattr(self.orb, "bot_name", "Clicky"))
        self.w_voice = QComboBox()
        self.w_voice.addItems(list(_NEURAL_VOICES.keys()))
        tv = QPushButton("Test Voice")
        tv.setObjectName("sec")
        tv.clicked.connect(lambda: speak_text(f"Hey! I am {self.w_name.text().strip() or 'Clicky'}, ready to help!", self.w_voice.currentText(), 2))
        l1.addWidget(QLabel("Companion Name:"))
        l1.addWidget(self.w_name)
        l1.addWidget(QLabel("Voice Persona:"))
        l1.addWidget(self.w_voice)
        l1.addWidget(tv)
        l1.addStretch()
        self.pages.addWidget(w1)

        w2 = QWidget()
        l2 = QVBoxLayout(w2)
        t2 = QLabel("Step 2 of 3  •  Connect Free AI Keys")
        t2.setStyleSheet("font-size: 20px; font-weight: 800;")
        s2 = QLabel("Paste a free Groq key (required for AI brain & voice). Optional Gemini key unlocks extra screen vision.")
        s2.setStyleSheet("color: #94a3b8;")
        s2.setWordWrap(True)
        l2.addWidget(t2)
        l2.addWidget(s2)
        self.w_gk = QLineEdit(open(GROQ_KEY_FILE).read().strip() if os.path.exists(GROQ_KEY_FILE) else "")
        self.w_gk.setPlaceholderText("gsk_...")
        self.w_gk.setEchoMode(QLineEdit.EchoMode.Password)
        self.w_gm = QLineEdit(open(GEMINI_KEY_FILE).read().strip() if os.path.exists(GEMINI_KEY_FILE) else "")
        self.w_gm.setPlaceholderText("Optional AIza... Gemini key")
        self.w_gm.setEchoMode(QLineEdit.EchoMode.Password)
        get_b = QPushButton("Get Free Groq Key (console.groq.com)")
        get_b.setObjectName("sec")
        get_b.clicked.connect(lambda: webbrowser.open("https://console.groq.com/keys"))
        l2.addWidget(QLabel("Groq API Key:"))
        l2.addWidget(self.w_gk)
        l2.addWidget(QLabel("Gemini Key (Optional):"))
        l2.addWidget(self.w_gm)
        l2.addWidget(get_b)
        l2.addStretch()
        self.pages.addWidget(w2)

        w3 = QWidget()
        l3 = QVBoxLayout(w3)
        t3 = QLabel("Step 3 of 3  •  You're Ready!")
        t3.setStyleSheet("font-size: 20px; font-weight: 800;")
        tips = QLabel(
            "• Say 'Hey Clicky' or press \\ (Backslash) to talk\n"
            "• Press Alt + G (or say 'clip that') to save last 30s of gameplay\n"
            "• Press Alt + X for FPS Crosshair  |  Alt + V for Clipboard Vault\n"
            "• Press Alt + L for Screen Laser Pen  |  Alt + Space for Command Bar"
        )
        tips.setStyleSheet("color: #cbd5e1; font-size: 13px; line-height: 1.5;")
        l3.addWidget(t3)
        l3.addSpacing(8)
        l3.addWidget(tips)
        l3.addStretch()
        self.pages.addWidget(w3)

        root.addWidget(self.pages)
        nav = QHBoxLayout()
        self.back_b = QPushButton("Back")
        self.back_b.setObjectName("sec")
        self.back_b.clicked.connect(lambda: self._go(-1))
        self.next_b = QPushButton("Next")
        self.next_b.setObjectName("pri")
        self.next_b.clicked.connect(lambda: self._go(1))
        nav.addWidget(self.back_b)
        nav.addStretch()
        nav.addWidget(self.next_b)
        root.addLayout(nav)
        self._sync_nav()

    def _sync_nav(self):
        idx = self.pages.currentIndex()
        self.back_b.setVisible(idx > 0)
        self.next_b.setText("Save & Launch Clicky" if idx == 2 else "Next")

    def _go(self, delta):
        idx = self.pages.currentIndex() + delta
        if idx >= 3:
            self._finish()
            return
        self.pages.setCurrentIndex(max(0, idx))
        self._sync_nav()

    def _finish(self):
        nm = self.w_name.text().strip() or "Clicky"
        vp = self.w_voice.currentText()
        self.orb.bot_name = nm
        self.orb.voice_pref = vp
        self.studio.name_in.setText(nm)
        self.studio.brand_lbl.setText(nm)
        self.studio.setWindowTitle(nm)
        if self.w_gk.text().strip():
            open(GROQ_KEY_FILE, "w", encoding="utf-8").write(self.w_gk.text().strip())
            self.studio.gk_ed.setText(self.w_gk.text().strip())
        if self.w_gm.text().strip():
            open(GEMINI_KEY_FILE, "w", encoding="utf-8").write(self.w_gm.text().strip())
            self.studio.gm_ed.setText(self.w_gm.text().strip())
        self.studio.top_pill.setText(_get_sys_telemetry())
        self.studio._persist()
        play_clicky_sfx("done", self.orb)
        self.accept()


class _MainThreadBridge(QObject):
    req_shot = pyqtSignal(str)
    req_vision = pyqtSignal(bool, int, object, list)
    req_clip_editor = pyqtSignal()
    req_clip_toast = pyqtSignal(str)
    req_crosshair = pyqtSignal()
    req_clip_vault = pyqtSignal()

    def __init__(self, orb):
        super().__init__(orb)
        self.req_shot.connect(self._do_shot)
        self.req_vision.connect(self._do_cap)
        self.req_clip_editor.connect(self._open_editor)
        self.req_clip_toast.connect(lambda txt: self.parent().clip_toast.show_toast(txt))
        self.req_crosshair.connect(lambda: self.parent().crosshair_ov.sync_state())
        self.req_clip_vault.connect(lambda: self.parent().clip_vault.toggle_open())

    def _open_editor(self):
        dlg = ClickyClipEditorDialog(self.parent())
        dlg.exec()

    def _do_shot(self, path):
        try:
            QGuiApplication.primaryScreen().grabWindow(0).save(path, "PNG")
        except Exception:
            pass

    def _do_cap(self, zoom, qual, ev, box):
        try:
            box.append(capture_screen_b64(zoom_cursor=zoom, quality=qual))
        except Exception:
            box.append((None, 0, 0, 1920, 1080))
        finally:
            ev.set()


def _patch_orb_customization(orb):
    saved = load_v30_state()
    pal = dict(DEFAULT_PALETTE)
    pal.update(saved.get("palette", {}))
    orb.palette = pal
    orb.bond = load_bond()
    orb.mic_level = 0.0
    orb.bubble = GlassReplyBubble(orb)
    orb.hud_enabled = bool(saved.get("hud_enabled", False))
    orb.anti_afk = bool(saved.get("anti_afk", False))
    orb.clip_enabled = bool(saved.get("clip_enabled", True))
    orb.game_only_clip = bool(saved.get("game_only_clip", True))
    orb.discord_client_id = str(saved.get("discord_client_id", DEFAULT_DISCORD_CLIENT_ID)).strip()
    orb.clip_mic_enabled = bool(saved.get("clip_mic_enabled", True))
    orb.orb_skin = str(saved.get("orb_skin", "Star Core"))
    orb.crosshair_enabled = bool(saved.get("crosshair_enabled", False))
    orb.timer_start = 0.0
    orb.timer_end = 0.0
    orb.timer_label = ""
    orb.clip_history = []
    orb.rpc_status = "Needs Discord App ID" if not orb.discord_client_id else "Connecting to Discord..."
    orb.replay_mgr = ReplayBufferManager(orb)
    if orb.clip_enabled:
        orb.replay_mgr.start()
    QApplication.instance().aboutToQuit.connect(orb.replay_mgr.stop)
    orb.wake_enabled = bool(saved.get("wake_enabled", True))
    orb.bot_name = str(saved.get("bot_name", "Clicky")).strip() or "Clicky"
    orb.laser_overlay = ScreenLaserOverlay(orb)
    orb.clip_toast = ClipSavedToast(orb)
    orb.crosshair_ov = FpsCrosshairOverlay(orb)
    orb.crosshair_ov.sync_state()
    orb.clip_vault = ClipboardHistoryPopup(orb)
    threading.Thread(target=init_soundboard, daemon=True).start()
    orb.hud = FloatingSystemHud(orb)
    orb._chess_win = None
    orb._gui_bridge = _MainThreadBridge(orb)

    orb.signals.toggle_laser.connect(orb.laser_overlay.toggle)
    orb.signals.toggle_hud.connect(lambda on: (orb.hud._tick() if on else orb.hud.hide()))

    def _launch_chess():
        orb._chess_win = ClickyChessDialog(orb)
        orb._chess_win.show()
        orb._chess_win.raise_()
        orb._chess_win.activateWindow()

    orb.signals.open_chess.connect(_launch_chess)
    _attach_orb_bounce_physics(orb)
    orb.signals.launch_bounce.connect(orb.launch_bounce)

    _start_discord_rpc_daemon(orb)
    _start_anti_afk_daemon(orb)
    if int(orb.bond.get("xp", 35)) >= 100:
        unlock_trophy("bond_lv3", None)

    orb.popup_note = lambda msg: orb.bubble.popup(msg)
    try:
        orb.signals.show_note.disconnect()
    except Exception:
        pass
    orb.signals.show_note.connect(orb.bubble.popup)

    orb.mod_flags = {m[0]: _MODULE_INIT_ENABLED.get(m[0], True) for m in MODULES_CATALOG}
    orb.mod_flags.update(saved.get("mod_flags", {}))
    orb.mod_values = {m[0]: m[3] for m in MODULES_CATALOG}
    orb.mod_values.update(saved.get("mod_values", {}))
    orb.mod_aliases = saved.get("mod_aliases", {})
    orb.custom_hex = pal.get("accent", "#7c5cff")
    orb.voice_pref = saved.get("voice_pref", "Kid (Ana Neural)")
    orb.voice_rate = int(saved.get("voice_rate", 2))
    orb.hotkey_vk = int(saved.get("hotkey_vk", 0xDC))
    sz = int(saved.get("orb_size", 64))
    orb.resize(sz, sz)
    orb.follow_cursor = orb.mod_flags.get("Cursor Follow Orb", True)
    orb.see_screen = orb.mod_flags.get("High-DPI Screen Vision", True)

    def _custom_paint(e):
        p = QPainter(orb)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = float(orb.width()), float(orb.height())
        cx, cy = w / 2.0, h / 2.0
        scale = w / 64.0
        pulse = math.sin(orb.phase) * 2.0 * scale
        pointing = orb.target_pt is not None and time.time() < orb.target_until and orb.mod_flags.get("Point-to-Click Arrows", True)
        r, g, b, _ = _hex_to_rgba(getattr(orb, "custom_hex", "#7c5cff"), 245)

        if orb.bond.get("enabled", True):
            mood = orb.bond.get("mood", "Hyped")
            if mood == "Zen":
                r, g, b = 45, 212, 191
            elif mood == "Playful":
                r, g, b = 236, 72, 153
            elif mood == "Overdrive":
                r, g, b = 249, 115, 22

        colors = {
            "idle": (QColor(r, g, b, 245), QColor(r, g, b, 85)),
            "listening": (QColor(244, 63, 94, 245), QColor(244, 63, 94, 85)),
            "thinking": (QColor(245, 158, 11, 245), QColor(245, 158, 11, 80)),
            "speaking": (QColor(16, 185, 129, 245), QColor(16, 185, 129, 80)),
        }
        core, halo = colors.get(orb.state, colors["idle"])
        if pointing:
            core, halo = QColor(192, 132, 252, 255), QColor(232, 121, 249, 110)

        glow = QRadialGradient(QPointF(cx, cy), 25.0 * scale + pulse)
        glow.setColorAt(0.0, core)
        glow.setColorAt(0.55, halo)
        glow.setColorAt(1.0, QColor(0, 0, 0, 0))
        p.setBrush(QBrush(glow))
        p.setPen(Qt.PenStyle.NoPen)
        p.drawEllipse(QPointF(cx, cy), 25.0 * scale + pulse, 25.0 * scale + pulse)

        if orb.state == "listening":
            lvl = min(1.0, float(getattr(orb, "mic_level", 0.0)) * 6.5)
            wave_r = (16.0 + lvl * 12.0) * scale
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.setPen(QPen(QColor(255, 110, 140, 210), 2.2))
            p.drawEllipse(QPointF(cx, cy), wave_r, wave_r)

        p.setBrush(Qt.BrushStyle.NoBrush)
        p.setPen(QPen(QColor(255, 255, 255, 155), 1.3))
        p.drawEllipse(QPointF(cx, cy), 14.5 * scale + pulse * 0.4, 14.5 * scale + pulse * 0.4)

        skin = getattr(orb, "orb_skin", "Star Core")
        if skin == "Cyber Eye":
            blink = (orb.phase % 18.0) > 17.4
            eye_h = 2.0 * scale if blink else 10.5 * scale
            p.setBrush(QBrush(QColor(12, 14, 28, 245)))
            p.setPen(QPen(QColor(255, 255, 255, 210), 1.4))
            p.drawEllipse(QPointF(cx, cy), 12.5 * scale, eye_h)
            if not blink:
                look_tgt = orb.target_pt if (orb.target_pt and time.time() < orb.target_until) else (QCursor.pos().x(), QCursor.pos().y())
                dx = max(-1.0, min(1.0, (look_tgt[0] - (orb.x() + cx)) / 240.0))
                dy = max(-1.0, min(1.0, (look_tgt[1] - (orb.y() + cy)) / 240.0))
                ix, iy = cx + dx * 4.5 * scale, cy + dy * 3.5 * scale
                p.setBrush(QBrush(core))
                p.setPen(Qt.PenStyle.NoPen)
                p.drawEllipse(QPointF(ix, iy), 5.8 * scale, 5.8 * scale)
                p.setBrush(QBrush(QColor(255, 255, 255, 245)))
                p.drawEllipse(QPointF(ix - 1.5 * scale, iy - 1.5 * scale), 2.0 * scale, 2.0 * scale)
        elif skin == "Reactor Ring":
            rot = int((orb.phase * 18) % 360)
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.setPen(QPen(QColor(255, 255, 255, 230), 2.6 * scale))
            for k in range(3):
                p.drawArc(int(cx - 11*scale), int(cy - 11*scale), int(22*scale), int(22*scale), (rot + k*120) * 16, 72 * 16)
            p.setBrush(QBrush(QColor(255, 255, 255, 245)))
            p.setPen(Qt.PenStyle.NoPen)
            p.drawEllipse(QPointF(cx, cy), 5.0 * scale + pulse * 0.25, 5.0 * scale + pulse * 0.25)
        elif skin == "Pixel Ghost":
            p.setBrush(QBrush(QColor(255, 255, 255, 245)))
            p.setPen(QPen(core, 1.3))
            p.drawRoundedRect(int(cx - 10*scale), int(cy - 10*scale), int(20*scale), int(20*scale), 8*scale, 8*scale)
            p.setBrush(QBrush(QColor(15, 18, 34)))
            p.setPen(Qt.PenStyle.NoPen)
            p.drawEllipse(QPointF(cx - 3.8*scale, cy - 2*scale), 2.1*scale, 2.6*scale)
            p.drawEllipse(QPointF(cx + 3.8*scale, cy - 2*scale), 2.1*scale, 2.6*scale)
        else:
            r_out, r_in = 12.5 * scale + pulse * 0.4, 4.2 * scale
            star = QPainterPath()
            for i in range(8):
                ang = (i * math.pi / 4.0) + (orb.phase * 0.15 if orb.state == "thinking" else 0.0)
                rad = r_out if i % 2 == 0 else r_in
                pt = QPointF(cx + math.cos(ang) * rad, cy + math.sin(ang) * rad)
                star.moveTo(pt) if i == 0 else star.lineTo(pt)
            star.closeSubpath()
            p.setBrush(QBrush(QColor(255, 255, 255, 245)))
            p.setPen(QPen(core, 1.2))
            p.drawPath(star)

        if getattr(orb, "timer_end", 0.0) > time.time():
            tot = max(1.0, orb.timer_end - getattr(orb, "timer_start", orb.timer_end - 1.0))
            frac = max(0.0, min(1.0, (orb.timer_end - time.time()) / tot))
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.setPen(QPen(QColor(52, 211, 153, 245), 2.8 * scale))
            p.drawArc(int(cx - 18*scale), int(cy - 18*scale), int(36*scale), int(36*scale), 90 * 16, -int(frac * 360 * 16))

        if pointing:
            bounce = math.sin(orb.phase * 1.8) * 2.5
            left_side = orb.target_pt[0] < 110
            tx = (6.0 - bounce) if left_side else (w - 6.0 + bounce)
            ty = (h - 8.0 + bounce) if left_side else (h - 6.0 + bounce)
            dx = 12.0 if left_side else -12.0
            arr = QPolygonF([QPointF(tx, ty), QPointF(tx + dx, ty - 4.0), QPointF(tx + (dx / 3.0), ty - 12.0)])
            p.setBrush(QBrush(QColor(253, 224, 71, 250)))
            p.setPen(QPen(QColor(88, 28, 135), 1.2))
            p.drawPolygon(arr)

    orb.paintEvent = _custom_paint

    def _gain_bond_xp(pts=10):
        if orb.bond.get("enabled", True):
            orb.bond["xp"] = int(orb.bond.get("xp", 0)) + pts
            save_bond(orb.bond)
            if int(orb.bond["xp"]) >= 100:
                unlock_trophy("bond_lv3", orb)

    def _extended_exec(spoken, depth=0):
        phon_map = [
            (r"\b(play|open|start)\s+(chest|chests|jest)\b", "play chess"),
            (r"\b(lawn chair|loncher|launch her)\b", "launcher"),
            (r"\b(mine pal|mind pal|my pal)\b", "prism launcher"),
            (r"\b(recycle been|recycled bin|trash can)\b", "recycle bin"),
            (r"\b(mini browser|many browser|minnie browser)\b", "mini browser"),
            (r"\b(anti a f k|anti-a-f-k|anti afk)\b", "anti afk"),
            (r"\b(low fi|low-fi|lo fi)\b", "lofi"),
        ]
        for pat, rep in phon_map:
            spoken = re.sub(pat, rep, spoken, flags=re.I)

        bname = str(getattr(orb, "bot_name", "Clicky")).strip() or "Clicky"
        sl = re.sub(
            rf"^(?:hey\s+|yo\s+|hi\s+|okay\s+|ok\s+)?(?:(?:{re.escape(bname.lower())}|clicky)[\s,]+)?(?:can\s+you\s+|could\s+you\s+|would\s+you\s+|please\s+)*",
            "", spoken.lower().strip(" ?!.")
        ).strip()

        if re.match(r"^(open|launch|start)\s+(steam|esteem|encino|seam|team)$", sl):
            for sp in (
                os.path.join(os.environ.get("ProgramFiles(x86)", r"C:\Program Files (x86)"), "Steam", "steam.exe"),
                os.path.join(os.environ.get("ProgramFiles", r"C:\Program Files"), "Steam", "steam.exe"),
            ):
                if os.path.exists(sp):
                    os.startfile(sp)
                    return "Opening Steam!"
            try:
                os.startfile("steam://open/main")
                return "Opening Steam!"
            except Exception:
                pass

        if any(k in sl for k in ("toggle bounce", "bounce mode", "throw mode", "physics mode")):
            orb.bounce_enabled = not getattr(orb, "bounce_enabled", True)
            if orb.bounce_enabled:
                orb.signals.launch_bounce.emit()
                return "Orb Bounce Physics ON! Flinging across your desktop!"
            return "Orb Bounce Physics OFF."
        if any(k in sl for k in ("bounce", "fling", "jump around", "do a flip")):
            orb.bounce_enabled = True
            orb.signals.launch_bounce.emit()
            return "Boing! Flinging across your desktop!"

        if any(w in sl for w in ("recycle", "trash", "bin")) and any(v in sl for v in ("empty", "clear", "clean", "wipe", "delete")):
            try:
                ctypes.windll.shell32.SHEmptyRecycleBinW(None, None, 0x0001 | 0x0002 | 0x0004)
            except Exception:
                subprocess.run(["powershell", "-NoProfile", "-WindowStyle", "Hidden", "-Command", "Clear-RecycleBin -Force -ErrorAction SilentlyContinue"], creationflags=0x08000000)
            return "Emptied your Recycle Bin!"

        if "recycle bin" in sl and any(v in sl for v in ("open", "show", "view")):
            os.startfile("shell:RecycleBinFolder")
            return "Opened Recycle Bin."

        _gain_bond_xp(10 if depth == 0 else 0)
        gk = open(GROQ_KEY_FILE, "r", encoding="utf-8").read().strip() if os.path.exists(GROQ_KEY_FILE) else ""
        gmk = open(GEMINI_KEY_FILE, "r", encoding="utf-8").read().strip() if os.path.exists(GEMINI_KEY_FILE) else ""

        if depth == 0:
            for mac in orb.bond.get("macros", []):
                trig = mac.get("trigger", "").strip().lower()
                if trig and (sl == trig or trig in sl):
                    results = [_extended_exec(step_cmd, depth=1) for step_cmd in mac.get("steps", [])]
                    return f"Executed {trig}: " + " ".join(results)

        for m_name, alias in orb.mod_aliases.items():
            al = alias.strip().lower()
            if al and (sl == al or al in sl) and orb.mod_flags.get(m_name, True):
                if "Screenshot" in m_name:
                    sl = "take a screenshot"
                elif "Volume Up" in m_name:
                    sl = "volume up"
                elif "Volume Down" in m_name:
                    sl = "volume down"
                elif "Mute" in m_name:
                    sl = "mute"
                elif "Play / Pause" in m_name:
                    sl = "pause music"
                elif "Next Track" in m_name:
                    sl = "next song"
                elif "Workstation Lock" in m_name:
                    sl = "lock pc"
                elif "Task Manager" in m_name:
                    subprocess.Popen(["taskmgr.exe"])
                    return "Opened Task Manager."

        if any(k in sl for k in ("volume up", "turn it up", "louder")):
            for _ in range(max(1, int(orb.mod_values.get("Master Volume Up", 5)))):
                _send_vk(0xAF)
            return "Turned volume up."
        if any(k in sl for k in ("volume down", "turn it down", "quieter")):
            for _ in range(max(1, int(orb.mod_values.get("Master Volume Down", 5)))):
                _send_vk(0xAE)
            return "Turned volume down."
        if sl in ("mute", "unmute", "mute audio", "mute volume"):
            _send_vk(0xAD)
            return "Toggled audio mute."
        if sl in ("pause", "play", "pause music", "play music", "resume music"):
            _send_vk(0xB3)
            return "Toggled media playback."
        if sl in ("next song", "skip song", "next track"):
            _send_vk(0xB0)
            return "Skipped to next track."
        if sl in ("previous song", "last song", "previous track"):
            _send_vk(0xB1)
            return "Went back to previous track."
        if any(k in sl for k in ("toggle crosshair", "crosshair", "fps dot")):
            orb.crosshair_enabled = not getattr(orb, "crosshair_enabled", False)
            orb._gui_bridge.req_crosshair.emit()
            save_v30_state(orb, orb.palette, orb.width())
            return "FPS Crosshair ON!" if orb.crosshair_enabled else "FPS Crosshair OFF."
        if any(k in sl for k in ("clipboard history", "clipboard vault", "show clipboard")):
            orb._gui_bridge.req_clip_vault.emit()
            return "Opened Clipboard History Vault!"
        if any(k in sl for k in ("timer", "pomodoro")) and any(w in sl for w in ("set", "start", "pomodoro", "minute", "second")):
            m_t = re.search(r"(\d+)\s*(hour|hr|min|minute|sec|second)", sl)
            if "pomodoro" in sl and not m_t:
                secs_t = int(orb.mod_values.get("Pomodoro Focus Ring", 25)) * 60
                lbl_t = f"{secs_t // 60}m Pomodoro"
            elif m_t:
                val_t, unit_t = int(m_t.group(1)), m_t.group(2)
                secs_t = val_t * (3600 if unit_t.startswith("h") else (60 if unit_t.startswith("m") else 1))
                lbl_t = f"{val_t} {unit_t}"
            else:
                secs_t, lbl_t = 300, "5 minutes"
            orb.timer_start = time.time()
            orb.timer_end = orb.timer_start + max(3, secs_t)
            orb.timer_label = lbl_t
            return f"Started {lbl_t} countdown ring around Clicky!"
        if sl.startswith("play ") or sl.startswith("soundboard "):
            sb_hit = play_soundboard(sl)
            if sb_hit:
                return f"Playing {sb_hit}!"
        if "chess" in sl:
            orb.signals.open_chess.emit()
            return "Chess board is ready! You are White, make your first move."
        if re.match(r"^(make|build|create)\s+(me\s+)?(a\s+|an\s+)?", sl):
            threading.Thread(target=lambda: generate_ai_widget(spoken, gk, orb), daemon=True).start()
            return "Building that custom mini-app for you right now!"
        if any(k in sl for k in ("pin window", "pin this window", "always on top", "unpin window", "unpin this window")):
            t, pinned = toggle_pin_foreground_window()
            if t:
                if pinned:
                    unlock_trophy("pin_master", orb)
                return f"{'Pinned' if pinned else 'Unpinned'} {t}."
            return "Focus another window first so I can pin it."
        if any(k in sl for k in ("game only clipping", "only clip gameplay", "gameplay only")):
            orb.game_only_clip = True
            save_v30_state(orb, orb.palette, orb.width())
            return "Game-Only Clipping Filter ON! Only recording & clipping active gameplay."
        if any(k in sl for k in ("clip anything", "clip desktop", "record desktop")):
            orb.game_only_clip = False
            save_v30_state(orb, orb.palette, orb.width())
            return "Game-Only Filter OFF — Clicky will clip anything on your screen."
        if any(k in sl for k in ("start clipping", "enable clipping", "enable clipper", "start replay")):
            orb.clip_enabled = True
            orb.replay_mgr.start()
            save_v30_state(orb, orb.palette, orb.width())
            return "Replay Clipper ON! Recording rolling 30-second buffer."
        if any(k in sl for k in ("stop clipping", "disable clipping", "disable clipper", "stop replay")):
            orb.clip_enabled = False
            orb.replay_mgr.stop()
            save_v30_state(orb, orb.palette, orb.width())
            return "Replay Clipper stopped."
        if any(k in sl for k in ("clip editor", "edit clip", "edit my clip", "trim clip", "edit last clip")):
            orb._gui_bridge.req_clip_editor.emit()
            return "Opening Clicky Clip Editor!"
        if any(k in sl for k in ("open clips", "show clips", "clips folder")):
            os.makedirs(CLIPS_DIR, exist_ok=True)
            os.startfile(CLIPS_DIR)
            return "Opened your Clicky Clips folder."
        if re.search(r"\b(clip that|clip it|save clip|clip the last|take a clip|make a clip)\b", sl):
            m_sec = re.search(r"(\d+)\s*(?:s|sec|secs|second|seconds)", sl)
            secs = int(m_sec.group(1)) if m_sec else 30
            out_p, msg = orb.replay_mgr.save_clip(secs)
            if out_p:
                play_clicky_sfx("done", orb)
                unlock_trophy("clip_lord", orb)
                orb._gui_bridge.req_clip_toast.emit(os.path.basename(out_p))
            return msg
        if any(k in sl for k in ("toggle laser", "laser pen", "laser pointer", "screen laser")):
            orb.signals.toggle_laser.emit()
            unlock_trophy("laser_pro", orb)
            return "Toggled Screen Laser Pen!"
        if any(k in sl for k in ("focus audio", "ambient audio", "rain sound", "brown noise")):
            on = toggle_focus_ambient(vol_pct=orb.mod_values.get("Focus Ambient Rain Audio", 35))
            if on:
                unlock_trophy("zen_focus", orb)
            return "Focus Ambient Audio ON!" if on else "Focus Ambient Audio OFF."
        if any(k in sl for k in ("clean downloads", "sort downloads", "organize downloads")):
            moved = organize_downloads_folder()
            unlock_trophy("clean_desk", orb)
            return f"Organized {moved} files in your Downloads folder!"
        if any(k in sl for k in ("show desktop", "minimize everything", "minimize all")):
            u = ctypes.windll.user32
            u.keybd_event(0x5B, 0, 0, 0); u.keybd_event(0x44, 0, 0, 0)
            u.keybd_event(0x44, 0, 2, 0); u.keybd_event(0x5B, 0, 2, 0)
            return "Minimized all windows."
        if sl in ("copy", "copy that", "copy it"):
            u = ctypes.windll.user32
            u.keybd_event(0x11, 0, 0, 0); u.keybd_event(0x43, 0, 0, 0)
            u.keybd_event(0x43, 0, 2, 0); u.keybd_event(0x11, 0, 2, 0)
            return "Copied to clipboard."
        if sl in ("paste", "paste that", "paste it"):
            u = ctypes.windll.user32
            u.keybd_event(0x11, 0, 0, 0); u.keybd_event(0x56, 0, 0, 0)
            u.keybd_event(0x56, 0, 2, 0); u.keybd_event(0x11, 0, 2, 0)
            return "Pasted!"
        if any(k in sl for k in ("optimize pc", "optimize my pc", "gaming boost", "boost fps", "clean temp")):
            subprocess.run(["powershell", "-NoProfile", "-WindowStyle", "Hidden", "-Command", r"Remove-Item -Path $env:TEMP\* -Recurse -Force -ErrorAction SilentlyContinue; ipconfig /flushdns | Out-Null; powercfg -setactive 8c5e7fda-e8bf-4a96-9a85-a6e23a8c635c 2>$null"], creationflags=0x08000000)
            _gain_bond_xp(15)
            return "Gaming Boost active! Cleared temp cache, flushed DNS, and enabled High Performance power."
        if "clipboard" in sl and any(v in sl for v in ("explain", "fix", "debug", "summarize", "rewrite", "translate")):
            clip_txt = _get_clipboard_text()
            if not clip_txt:
                return "Your clipboard is empty — copy some text or code first!"
            ans = ask_groq(f"{spoken}:\n\n{clip_txt[:2200]}", gk, bot_name=bname)
            if any(v in sl for v in ("fix", "rewrite", "translate")):
                _set_clipboard_text(ans)
            return ans
        if any(k in sl for k in ("toggle hud", "show hud", "hide hud", "system hud", "fps hud")):
            orb.hud_enabled = not getattr(orb, "hud_enabled", False)
            orb.signals.toggle_hud.emit(orb.hud_enabled)
            return "Live System Telemetry HUD enabled!" if orb.hud_enabled else "System Telemetry HUD hidden."
        if "screenshot" in sl:
            shot_path = os.path.join(os.environ["USERPROFILE"], "Desktop", f"Clicky_Shot_{int(time.time())}.png")
            orb._gui_bridge.req_shot.emit(shot_path)
            return "Saved screenshot to your Desktop."
        if sl in ("lock pc", "lock my pc", "lock computer", "lock workstation"):
            ctypes.windll.user32.LockWorkStation()
            return "Locking workstation."
        if sl.startswith("search for ") or sl.startswith("google "):
            q = re.sub(r"^(search for|google)\s+", "", sl).strip()
            if q:
                webbrowser.open(f"https://www.google.com/search?q={urllib.parse.quote(q)}")
                return f"Searching Google for {q}."
        if sl.startswith("search youtube for "):
            q = sl.replace("search youtube for ", "", 1).strip()
            if q:
                webbrowser.open(f"https://www.youtube.com/results?search_query={urllib.parse.quote(q)}")
                return f"Searching YouTube for {q}."
        if sl.startswith("type "):
            t = spoken[5:].strip()
            win32_type_text(t)
            return f"Typed {t}."
        if "remember " in sl:
            fact = spoken[spoken.lower().find("remember ") + 9:].strip()
            if fact:
                add_memory_fact(fact)
                _gain_bond_xp(10)
                return f"Got it, I will remember that {fact}."
        if sl in ("click it", "click there", "click that", "press it", "click"):
            pt = orb.target_pt or orb.last_pointed_pt
            if pt:
                win32_click_at(pt[0], pt[1])
                orb.target_pt = None
                return "Clicked it for you."
            return "Ask me to point to something first, then say click it."
        if re.match(r"^(open|launch|start|run)\s+", sl):
            launched = launch_desktop_shortcut(spoken)
            return f"Opening {launched}." if launched else ask_groq(spoken, gk, bot_name=bname)
        if re.match(r"^(close|quit|exit|kill|stop)\s+", sl) and "clicky" not in sl.split()[-1]:
            closed = close_desktop_app(spoken)
            return f"Closed {closed}." if closed else ask_groq(spoken, gk, bot_name=bname)

        wants_point = any(k in sl for k in ("where", "click", "find", "show", "point", "locate", "button", "tab", "icon"))
        if orb.see_screen and wants_point and orb.mod_flags.get("Desktop Icon Locator", True):
            min_r = max(0.45, min(0.90, float(orb.mod_values.get("Desktop Icon Locator", 68)) / 100.0))
            hit = find_exact_screen_target(spoken, min_ratio=min_r)
            if hit:
                lx, ly, label_name = hit
                orb.signals.point_target.emit(lx, ly)
                _gain_bond_xp(5)
                return f"Right here! Click {label_name}."

        use_zoom = any(k in sl for k in ("zoom", "near my cursor", "under my cursor", "tiny", "small text", "read this"))
        if orb.see_screen and (use_zoom or any(k in sl for k in ("screen", "see", "look", "where", "click", "point", "show", "find", "button", "icon", "tab", "window", "on my", "here", "this"))):
            ev = threading.Event()
            box = []
            qual = int(orb.mod_values.get("High-DPI Screen Vision", 90))
            orb._gui_bridge.req_vision.emit(use_zoom, qual, ev, box)
            ev.wait(2.5)
            img_b64, vx, vy, sw, sh = box[0] if box else (None, 0, 0, 1920, 1080)
            if img_b64:
                try:
                    ans, nx, ny = ask_vision_smart(spoken, img_b64, gk, gmk, bot_name=bname)
                    if nx is not None and ny is not None and not use_zoom:
                        orb.signals.point_target.emit(
                            int(vx + (max(0.0, min(1000.0, nx)) / 1000.0) * sw),
                            int(vy + (max(0.0, min(1000.0, ny)) / 1000.0) * sh)
                        )
                    _gain_bond_xp(5)
                    return ans
                except Exception as vex:
                    return f"Vision check error: {vex}"

        mood_tag = f" [Current mood: {orb.bond.get('mood', 'Hyped')} — match this subtle vibe]" if orb.bond.get("enabled", True) else ""
        return ask_groq(spoken + mood_tag, gk, bot_name=bname)

    orb._execute_command = _extended_exec

    def _patched_start_listening(from_wake=False):
        if orb.state != "idle":
            return
        if not os.path.exists(GROQ_KEY_FILE):
            orb.signals.show_note.emit("Add your Groq API key in API Credentials first.")
            return
        orb.stop_recording.clear()

        def _rec_worker():
            wp = None
            try:
                orb.signals.state_changed.emit("listening")
                orb.signals.show_note.emit("Listening for command..." if from_wake else "Listening... (Press hotkey when done)")
                wp = os.path.join(BASE_DIR, f"tmp_{int(time.time()*1000)}.wav")
                max_s = float(orb.mod_values.get("Push-to-Talk Voice", 20))
                if not _record_winmm_ptt(wp, orb, max_secs=max_s, from_wake=from_wake):
                    orb.signals.show_note.emit("No microphone detected.")
                    return
                if _wav_rms(wp) <= 90.0:
                    orb.signals.show_note.emit("Didn't hear any voice.")
                    return
                orb.signals.state_changed.emit("thinking")
                gk = open(GROQ_KEY_FILE, "r", encoding="utf-8").read().strip()
                spoken = transcribe_groq(wp, gk)
                if not spoken:
                    orb.signals.show_note.emit("Didn't hear any words.")
                    return
                orb.signals.show_note.emit(f"You: {spoken}")
                orb.signals.console_reply.emit(f'<b style="color:#94a3b8;">Voice:</b> {spoken}')
                ans = orb._execute_command(spoken)
                orb.signals.state_changed.emit("speaking")
                orb.signals.show_note.emit(ans)
                orb.signals.console_reply.emit(f'<b style="color:{orb.custom_hex};">{orb.bot_name}:</b> {ans}')
                if orb.mod_flags.get("Neural TTS Replies", True):
                    speak_text(ans, getattr(orb, "voice_pref", "Kid (Ana Neural)"), getattr(orb, "voice_rate", 2))
            except Exception as ex:
                orb.signals.show_note.emit(f"Error: {ex}")
            finally:
                orb.mic_level = 0.0
                if wp and os.path.exists(wp):
                    try:
                        os.remove(wp)
                    except Exception:
                        pass
                orb.signals.state_changed.emit("idle")

        threading.Thread(target=_rec_worker, daemon=True).start()

    orb.start_listening = _patched_start_listening


# --- Studio GUI Components ---
class QuickCommandPalette(QWidget):
    def __init__(self, win):
        super().__init__()
        self.win = win
        self.setWindowFlags(Qt.WindowType.FramelessWindowHint | Qt.WindowType.WindowStaysOnTopHint | Qt.WindowType.Tool)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground)
        self.resize(580, 64)
        lay = QHBoxLayout(self)
        lay.setContentsMargins(0, 0, 0, 0)
        self.box = QFrame()
        self.box.setObjectName("palBox")
        bl = QHBoxLayout(self.box)
        bl.setContentsMargins(18, 10, 14, 10)
        self.inp = QLineEdit()
        self.inp.setPlaceholderText("Command Clicky (e.g., 'open Steam', 'volume up', 'where is Chrome?')...")
        self.inp.returnPressed.connect(self._submit)
        bl.addWidget(self.inp)
        lay.addWidget(self.box)
        self.restyled()

    def restyled(self):
        pal = self.win.palette
        self.box.setStyleSheet(f"QFrame#palBox {{ background-color: {pal['bg_card']}; border: 2px solid {pal['accent']}; border-radius: 16px; }}")
        self.inp.setStyleSheet(f"QLineEdit {{ background: transparent; color: {pal['text_main']}; border: none; font-size: 15px; font-weight: 600; }}")

    def toggle_open(self):
        if self.isVisible():
            self.hide()
            return
        self.restyled()
        scr = QGuiApplication.primaryScreen().geometry()
        self.move(scr.x() + (scr.width() - self.width()) // 2, scr.y() + int(scr.height() * 0.24))
        self.inp.clear()
        self.show()
        self.raise_()
        self.activateWindow()
        self.inp.setFocus()

    def _submit(self):
        txt = self.inp.text().strip()
        self.hide()
        if not txt:
            return
        self.win.feed.append(f'<b style="color:#94a3b8;">Palette:</b> {txt}')

        def _w():
            ans = self.win.orb._execute_command(txt)
            self.win.orb.signals.show_note.emit(ans)
            self.win.orb.signals.console_reply.emit(f'<b style="color:{self.win.palette["accent"]};">{self.win.orb.bot_name}:</b> {ans}')
            if self.win.orb.mod_flags.get("Neural TTS Replies", True):
                speak_text(ans, self.win.orb.voice_pref, self.win.orb.voice_rate)

        threading.Thread(target=_w, daemon=True).start()


class MiniBrandOrb(QWidget):
    def __init__(self, win):
        super().__init__()
        self.win = win
        self.setFixedSize(36, 36)
        self.phase = 0.0
        t = QTimer(self)
        t.timeout.connect(self._step)
        t.start(30)

    def _step(self):
        self.phase += 0.12
        self.update()

    def paintEvent(self, e):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        cx, cy = 18.0, 18.0
        pulse = math.sin(self.phase) * 1.4
        r, g, b, _ = _hex_to_rgba(self.win.palette["accent"], 240)
        glow = QRadialGradient(QPointF(cx, cy), 15.0 + pulse)
        glow.setColorAt(0.0, QColor(r, g, b, 245))
        glow.setColorAt(0.6, QColor(r, g, b, 80))
        glow.setColorAt(1.0, QColor(0, 0, 0, 0))
        p.setBrush(QBrush(glow))
        p.setPen(Qt.PenStyle.NoPen)
        p.drawEllipse(QPointF(cx, cy), 15.0 + pulse, 15.0 + pulse)
        star = QPainterPath()
        for i in range(8):
            ang = i * math.pi / 4.0
            rad = (8.5 + pulse * 0.3) if i % 2 == 0 else 2.8
            pt = QPointF(cx + math.cos(ang) * rad, cy + math.sin(ang) * rad)
            star.moveTo(pt) if i == 0 else star.lineTo(pt)
        star.closeSubpath()
        p.setBrush(QBrush(QColor(255, 255, 255, 250)))
        p.drawPath(star)


class PillSwitch(QPushButton):
    def __init__(self, checked=True, win=None, on_toggle=None):
        super().__init__()
        self.setCheckable(True)
        self.setChecked(checked)
        self.win = win
        self.setFixedSize(46, 24)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        if on_toggle:
            self.toggled.connect(on_toggle)

    def paintEvent(self, e):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        on = self.isChecked()
        ac = self.win.palette["accent"] if self.win else "#7c5cff"
        r, g, b, _ = _hex_to_rgba(ac, 255)
        bg = QColor(r, g, b) if on else QColor(24, 27, 44)
        border = QColor(min(255, r + 40), min(255, g + 40), min(255, b + 40)) if on else QColor(42, 47, 74)
        p.setBrush(QBrush(bg))
        p.setPen(QPen(border, 1.2))
        p.drawRoundedRect(1, 1, 44, 22, 11, 11)
        p.setBrush(QBrush(QColor(255, 255, 255)))
        p.setPen(Qt.PenStyle.NoPen)
        p.drawEllipse(25 if on else 4, 4, 16, 16)


class ClickyStudioWindow(QMainWindow):
    def __init__(self, orb):
        super().__init__()
        self.orb = orb
        _patch_orb_customization(self.orb)
        self._drag_pos = None
        self.module_rows = []
        self.switches = []
        self.palette = dict(self.orb.palette)
        self.color_inputs = {}
        self.color_swatches = {}
        self._state_filter = "all"

        self.setWindowTitle(self.orb.bot_name)
        self.setWindowFlags(Qt.WindowType.FramelessWindowHint | Qt.WindowType.Window)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground)
        self.resize(1180, 770)
        self._apply_theme_css()

        shell = QWidget()
        shell.setObjectName("rootShell")
        self.setCentralWidget(shell)
        main_h = QHBoxLayout(shell)
        main_h.setContentsMargins(0, 0, 0, 0)
        main_h.setSpacing(0)

        sb = QWidget()
        sb.setObjectName("sidebar")
        sb.setFixedWidth(235)
        sbl = QVBoxLayout(sb)
        sbl.setContentsMargins(18, 22, 18, 18)
        sbl.setSpacing(6)

        brand_row = QHBoxLayout()
        brand_row.setSpacing(10)
        self.mini_orb = MiniBrandOrb(self)
        brand_row.addWidget(self.mini_orb)
        b_col = QVBoxLayout()
        b_col.setSpacing(1)
        self.brand_lbl = QLabel(getattr(self.orb, "bot_name", "Clicky"))
        self.brand_lbl.setObjectName("brand")
        b_sub = QLabel("Release 8.0  •  278 Modules")
        b_sub.setObjectName("ver")
        b_col.addWidget(self.brand_lbl)
        b_col.addWidget(b_sub)
        brand_row.addLayout(b_col)
        brand_row.addStretch()
        sbl.addLayout(brand_row)
        sbl.addSpacing(12)

        nav_scroll = QScrollArea()
        nav_scroll.setWidgetResizable(True)
        nav_cont = QWidget()
        nav_cont.setStyleSheet("background: transparent;")
        nl = QVBoxLayout(nav_cont)
        nl.setContentsMargins(0, 0, 4, 0)
        nl.setSpacing(4)

        m_lbl = QLabel("CATEGORIES")
        m_lbl.setObjectName("secHdr")
        nl.addWidget(m_lbl)
        nl.addSpacing(3)

        self.nav_btns = []
        self.stack = QStackedWidget()

        cats = ["All Modules", "Voice", "Vision", "Automation", "Web", "Gaming", "Productivity", "Media", "System", "Developer", "AI Core"]
        for idx, cname in enumerate(cats):
            btn = QPushButton(cname)
            btn.setObjectName("navItem")
            btn.setProperty("active", idx == 0)
            btn.setCursor(Qt.CursorShape.PointingHandCursor)
            btn.clicked.connect(lambda _, i=idx, name=cname: self._nav_click(i, 0, name))
            nl.addWidget(btn)
            self.nav_btns.append(btn)

        nl.addSpacing(14)
        c_lbl = QLabel("STUDIO & CONFIG")
        c_lbl.setObjectName("secHdr")
        nl.addWidget(c_lbl)
        nl.addSpacing(3)

        cfg_defs = [
            ("Theme & Configs", 1), ("Pro Tools & Trophies", 11), ("Creator & HUD", 9),
            ("Tasks & Scheduler", 8), ("Friendship & Mood", 6), ("Macros & Routines", 7),
            ("Updates & EA", 10), ("Voice & Hotkeys", 2), ("API Credentials", 3),
            ("Live Console", 4), ("Memory Vault", 5)
        ]
        for offset, (lbl, target_pg) in enumerate(cfg_defs):
            idx = len(cats) + offset
            btn = QPushButton(lbl)
            btn.setObjectName("navItem")
            btn.setProperty("active", False)
            btn.setCursor(Qt.CursorShape.PointingHandCursor)
            btn.clicked.connect(lambda _, i=idx, pg=target_pg, name=lbl: self._nav_click(i, pg, name))
            nl.addWidget(btn)
            self.nav_btns.append(btn)

        nl.addStretch()
        nav_scroll.setWidget(nav_cont)
        sbl.addWidget(nav_scroll)

        sbl.addSpacing(8)
        self.inject_status = QLabel("●  Orb Active")
        self.inject_status.setObjectName("statusOn")
        sbl.addWidget(self.inject_status)
        sbl.addSpacing(4)

        self.inject_btn = QPushButton("Eject Orb")
        self.inject_btn.setObjectName("primaryBtn")
        self.inject_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.inject_btn.clicked.connect(self._toggle_inject)
        sbl.addWidget(self.inject_btn)

        exit_b = QPushButton("Quit Client")
        exit_b.setObjectName("ghostBtn")
        exit_b.setCursor(Qt.CursorShape.PointingHandCursor)
        exit_b.clicked.connect(QApplication.quit)
        sbl.addWidget(exit_b)

        sbl.addSpacing(8)
        credit_lbl = QLabel("Made by Zerkz")
        credit_lbl.setObjectName("creditLbl")
        credit_lbl.setAlignment(Qt.AlignmentFlag.AlignCenter)
        sbl.addWidget(credit_lbl)
        main_h.addWidget(sb)

        right_col = QVBoxLayout()
        right_col.setContentsMargins(0, 0, 0, 0)
        right_col.setSpacing(0)

        top_bar = QHBoxLayout()
        top_bar.setContentsMargins(32, 16, 22, 0)
        self.top_pill = QLabel(_get_sys_telemetry())
        self.top_pill.setObjectName("topPill")
        top_bar.addWidget(self.top_pill)
        top_bar.addStretch()

        min_b = QPushButton("—")
        min_b.setObjectName("winBtn")
        min_b.setFixedSize(30, 30)
        min_b.setCursor(Qt.CursorShape.PointingHandCursor)
        min_b.clicked.connect(self.showMinimized)
        cls_b = QPushButton("✕")
        cls_b.setObjectName("winBtn")
        cls_b.setFixedSize(30, 30)
        cls_b.setCursor(Qt.CursorShape.PointingHandCursor)
        cls_b.clicked.connect(self.hide)
        top_bar.addWidget(min_b)
        top_bar.addWidget(cls_b)
        right_col.addLayout(top_bar)

        self._tel_timer = QTimer(self)
        self._tel_timer.timeout.connect(lambda: self.top_pill.setText(_get_sys_telemetry()))
        self._tel_timer.start(3000)

        right_col.addWidget(self.stack)
        main_h.addLayout(right_col)

        # Build pages in exact index order 0..11
        self._build_modules_page()      # 0
        self._build_theme_config_page() # 1
        self._build_voice_page()        # 2
        self._build_keys_page()         # 3
        self._build_console_page()      # 4
        self._build_memory_page()       # 5
        self._build_bond_page()         # 6
        self._build_macros_page()       # 7
        self._build_tasks_page()        # 8
        self._build_creator_hud_page()  # 9
        self._build_updates_page()      # 10
        self._build_pro_tools_page()    # 11

        self.orb.signals.console_reply.connect(self.feed.append)
        self.palette_popup = QuickCommandPalette(self)

        if not os.path.exists(GROQ_KEY_FILE):
            api_btn_idx = len(cats) + [lbl for lbl, _ in cfg_defs].index("API Credentials")
            self._nav_click(api_btn_idx, 3, "API Credentials")

    def _persist(self):
        save_v30_state(self.orb, self.palette, self.orb.width())

    def _apply_theme_css(self):
        p = self.palette
        ac, bgm, bgs, bgc, brd, txt = p["accent"], p["bg_main"], p["bg_sidebar"], p["bg_card"], p["border"], p["text_main"]
        self.setStyleSheet(f"""
            QWidget#rootShell {{ background-color: {bgm}; border: 1px solid {brd}; border-radius: 20px; }}
            QWidget#sidebar {{ background-color: {bgs}; border-right: 1px solid {brd}; border-top-left-radius: 20px; border-bottom-left-radius: 20px; }}
            QFrame#card {{ background-color: {bgc}; border: 1px solid {brd}; border-radius: 14px; }}
            QFrame#card:hover {{ border: 1px solid {ac}; }}
            QFrame#card[active="true"] {{ background-color: {bgc}; border: 1px solid {ac}; }}
            QLabel {{ color: {txt}; font-family: 'Segoe UI', sans-serif; font-size: 13px; }}
            QLabel#brand {{ font-size: 20px; font-weight: 800; color: {txt}; letter-spacing: 0.4px; }}
            QLabel#ver {{ font-size: 11px; color: #7c85a6; }}
            QLabel#secHdr {{ font-size: 10px; font-weight: 800; color: #64748b; letter-spacing: 1.6px; }}
            QLabel#pageHdr {{ font-size: 26px; font-weight: 800; color: {txt}; }}
            QLabel#subCount {{ font-size: 13px; color: #7c85a6; }}
            QLabel#topPill {{ background-color: {bgc}; color: #8b93b8; border: 1px solid {brd}; border-radius: 11px; padding: 4px 12px; font-size: 10px; font-weight: 800; letter-spacing: 1.2px; }}
            QLabel#catBadge {{ background-color: {bgm}; color: {ac}; border: 1px solid {brd}; border-radius: 8px; padding: 2px 8px; font-size: 10px; font-weight: 700; }}
            QLabel#modTitle {{ font-size: 15px; font-weight: 700; color: {txt}; }}
            QLabel#modDesc {{ font-size: 12px; color: #7c85a6; }}
            QFrame#drawerBox {{ background-color: {bgm}; border: 1px solid {brd}; border-radius: 10px; }}
            QLabel#statusOn {{ color: #34d399; font-size: 11px; font-weight: 700; padding-left: 4px; }}
            QLabel#statusOff {{ color: #64748b; font-size: 11px; font-weight: 700; padding-left: 4px; }}
            QLabel#creditLbl {{ color: #64748b; font-size: 11px; font-weight: 700; letter-spacing: 1px; padding-top: 4px; }}
            QPushButton#navItem {{ background-color: transparent; color: #8b93b8; border: none; border-radius: 10px; padding: 8px 12px; text-align: left; font-size: 13px; font-weight: 600; }}
            QPushButton#navItem:hover {{ background-color: {bgc}; color: {txt}; }}
            QPushButton#navItem[active="true"] {{ background-color: {bgc}; color: {txt}; border: 1px solid {ac}; }}
            QPushButton#pillFilter {{ background-color: {bgc}; color: #8b93b8; border: 1px solid {brd}; border-radius: 12px; padding: 5px 12px; font-size: 11px; font-weight: 700; }}
            QPushButton#pillFilter:hover {{ color: {txt}; border-color: {ac}; }}
            QPushButton#pillFilter[active="true"] {{ background-color: {ac}; color: #ffffff; border-color: {ac}; }}
            QLineEdit, QComboBox, QListWidget, QTextEdit {{ background-color: {bgm}; color: {txt}; border: 1px solid {brd}; border-radius: 11px; padding: 9px 14px; font-size: 13px; }}
            QLineEdit:focus, QComboBox:focus, QTextEdit:focus {{ border: 1px solid {ac}; }}
            QPushButton#primaryBtn {{ background-color: {ac}; color: #ffffff; border: none; border-radius: 11px; padding: 9px 16px; font-size: 12px; font-weight: 700; }}
            QPushButton#ghostBtn {{ background-color: {bgc}; color: {txt}; border: 1px solid {brd}; border-radius: 11px; padding: 8px 14px; font-size: 12px; font-weight: 600; }}
            QPushButton#ghostBtn:hover {{ border-color: {ac}; }}
            QPushButton#winBtn {{ background-color: {bgc}; color: #7c85a6; border: 1px solid {brd}; border-radius: 15px; font-size: 12px; font-weight: 700; }}
            QPushButton#winBtn:hover {{ border-color: {ac}; color: {txt}; }}
            QPushButton#chevBtn {{ background-color: transparent; color: #7c85a6; border: none; font-size: 16px; font-weight: 700; }}
            QPushButton#chevBtn:hover {{ color: {txt}; }}
            QScrollArea {{ border: none; background: transparent; }}
            QScrollBar:vertical {{ background: transparent; width: 7px; margin: 2px; }}
            QScrollBar::handle:vertical {{ background: {brd}; border-radius: 3px; min-height: 28px; }}
            QScrollBar::handle:vertical:hover {{ background: {ac}; }}
            QScrollBar::add-line:vertical, QScrollBar::sub-line:vertical {{ height: 0px; }}
        """)

    def _update_palette_key(self, key, hex_val):
        if not hex_val.startswith("#"):
            hex_val = "#" + hex_val
        if len(hex_val) != 7:
            return
        self.palette[key] = hex_val
        self.orb.palette[key] = hex_val
        if key == "accent":
            self.orb.custom_hex = hex_val
            self.orb.update()
            self.mini_orb.update()
            for sw in self.switches:
                sw.update()
        if key in self.color_inputs:
            self.color_inputs[key].setText(hex_val)
        if key in self.color_swatches:
            self.color_swatches[key].setStyleSheet(f"background-color: {hex_val}; border: 1px solid #475569; border-radius: 8px;")
        self._apply_theme_css()
        self._persist()

    def _apply_preset_palette(self, preset_dict):
        for k, v in preset_dict.items():
            if k in DEFAULT_PALETTE:
                self._update_palette_key(k, v)

    def _toggle_inject(self):
        if self.orb.isVisible():
            self.orb.hide()
            self.inject_btn.setText("Inject Orb")
            self.inject_status.setText("○  Orb Ejected")
            self.inject_status.setObjectName("statusOff")
        else:
            self.orb.show()
            self.orb.raise_()
            self.inject_btn.setText("Eject Orb")
            self.inject_status.setText("●  Orb Active")
            self.inject_status.setObjectName("statusOn")
        self.inject_status.style().unpolish(self.inject_status)
        self.inject_status.style().polish(self.inject_status)

    def mousePressEvent(self, e):
        if e.button() == Qt.MouseButton.LeftButton and e.position().y() <= 48:
            self._drag_pos = e.globalPosition().toPoint() - self.frameGeometry().topLeft()

    def mouseMoveEvent(self, e):
        if self._drag_pos and (e.buttons() & Qt.MouseButton.LeftButton):
            self.move(e.globalPosition().toPoint() - self._drag_pos)

    def mouseReleaseEvent(self, e):
        self._drag_pos = None

    def _nav_click(self, btn_idx, page_idx, label_text):
        self.stack.setCurrentIndex(page_idx)
        for i, b in enumerate(self.nav_btns):
            b.setProperty("active", i == btn_idx)
            b.style().unpolish(b)
            b.style().polish(b)
        if page_idx == 0:
            self.mod_hdr.setText(label_text)
            self._filter_modules(cat=label_text)
        elif page_idx == 11 and hasattr(self, "_ref_trophies"):
            self._ref_trophies()

    def _build_modules_page(self):
        p0 = QWidget()
        lay = QVBoxLayout(p0)
        lay.setContentsMargins(32, 10, 32, 26)
        lay.setSpacing(14)

        hdr_row = QHBoxLayout()
        title_col = QVBoxLayout()
        title_col.setSpacing(3)
        self.mod_hdr = QLabel("All Modules")
        self.mod_hdr.setObjectName("pageHdr")
        en_cnt = sum(1 for m in MODULES_CATALOG if self.orb.mod_flags.get(m[0], True))
        self.mod_count_lbl = QLabel(f"{len(MODULES_CATALOG)} modules  •  {en_cnt} enabled")
        self.mod_count_lbl.setObjectName("subCount")
        title_col.addWidget(self.mod_hdr)
        title_col.addWidget(self.mod_count_lbl)
        hdr_row.addLayout(title_col)
        hdr_row.addStretch()

        self.search_in = QLineEdit()
        self.search_in.setPlaceholderText("Search 278 modules...")
        self.search_in.setFixedWidth(260)
        self.search_in.textChanged.connect(lambda _: self._filter_modules())
        hdr_row.addWidget(self.search_in)
        lay.addLayout(hdr_row)

        fbar = QHBoxLayout()
        fbar.setSpacing(8)
        self.filter_pills = {}
        for fkey, flabel in [("all", "All"), ("on", "Enabled"), ("off", "Disabled")]:
            fp = QPushButton(flabel)
            fp.setObjectName("pillFilter")
            fp.setProperty("active", fkey == "all")
            fp.setCursor(Qt.CursorShape.PointingHandCursor)
            fp.clicked.connect(lambda _, k=fkey: self._set_state_filter(k))
            fbar.addWidget(fp)
            self.filter_pills[fkey] = fp
        fbar.addStretch()
        en_all_b = QPushButton("Enable Visible")
        en_all_b.setObjectName("ghostBtn")
        en_all_b.setCursor(Qt.CursorShape.PointingHandCursor)
        en_all_b.clicked.connect(self._enable_visible)
        fbar.addWidget(en_all_b)
        lay.addLayout(fbar)

        scroll = QScrollArea()
        scroll.setWidgetResizable(True)
        cont = QWidget()
        cont.setStyleSheet("background: transparent;")
        self.rows_lay = QVBoxLayout(cont)
        self.rows_lay.setContentsMargins(0, 0, 8, 0)
        self.rows_lay.setSpacing(14)

        self._active_cat = "All Modules"
        for title, cat, desc, def_val, mn_val, mx_val, unit in MODULES_CATALOG:
            init_on = bool(self.orb.mod_flags.get(title, _MODULE_INIT_ENABLED.get(title, True)))
            cur_val = int(self.orb.mod_values.get(title, def_val))
            cur_alias = str(self.orb.mod_aliases.get(title, ""))
            tip = _MODULE_TIPS.get(title, desc)

            row = QFrame()
            row.setObjectName("card")
            row.setProperty("active", init_on)
            outer_r = QVBoxLayout(row)
            outer_r.setContentsMargins(20, 15, 20, 15)
            outer_r.setSpacing(12)

            top_r = QHBoxLayout()
            txt_col = QVBoxLayout()
            txt_col.setSpacing(4)
            title_line = QHBoxLayout()
            title_line.setSpacing(8)
            t_l = QLabel(title)
            t_l.setObjectName("modTitle")
            c_badge = QLabel(cat)
            c_badge.setObjectName("catBadge")
            title_line.addWidget(t_l)
            title_line.addWidget(c_badge)
            title_line.addStretch()

            d_l = QLabel(desc)
            d_l.setObjectName("modDesc")
            txt_col.addLayout(title_line)
            txt_col.addWidget(d_l)
            top_r.addLayout(txt_col)
            top_r.addStretch()

            drawer = QFrame()
            drawer.setObjectName("drawerBox")
            dl = QVBoxLayout(drawer)
            dl.setContentsMargins(14, 12, 14, 12)
            dl.setSpacing(10)
            tip_l = QLabel(tip)
            tip_l.setStyleSheet("color:#94a3b8; font-size:12px;")
            tip_l.setWordWrap(True)
            dl.addWidget(tip_l)

            ctrl_row = QHBoxLayout()
            val_lbl = QLabel(f"{cur_val} {unit}")
            val_lbl.setStyleSheet("font-size:12px; font-weight:600;")
            val_lbl.setFixedWidth(135)
            sl = QSlider(Qt.Orientation.Horizontal)
            sl.setRange(mn_val, mx_val)
            sl.setValue(max(mn_val, min(mx_val, cur_val)))

            def _on_sl(v, m_t=title, u_l=unit, lw=val_lbl):
                lw.setText(f"{v} {u_l}")
                self.orb.mod_values[m_t] = v
                self._persist()

            sl.valueChanged.connect(_on_sl)
            note_in = QLineEdit(cur_alias)
            note_in.setPlaceholderText("Custom voice trigger alias...")
            note_in.setFixedWidth(195)

            def _on_alias(txt, m_t=title):
                self.orb.mod_aliases[m_t] = txt
                self._persist()

            note_in.textChanged.connect(_on_alias)
            ctrl_row.addWidget(val_lbl)
            ctrl_row.addWidget(sl)
            ctrl_row.addWidget(note_in)
            dl.addLayout(ctrl_row)
            drawer.hide()

            chev = QPushButton("›")
            chev.setObjectName("chevBtn")
            chev.setFixedSize(28, 28)
            chev.setCursor(Qt.CursorShape.PointingHandCursor)

            def _toggle_drawer(_, dr=drawer, ch=chev):
                vis = not dr.isVisible()
                dr.setVisible(vis)
                ch.setText("⌄" if vis else "›")

            chev.clicked.connect(_toggle_drawer)
            top_r.addWidget(chev)

            sw = PillSwitch(checked=init_on, win=self)

            def _on_toggled(state, r=row, m_t=title):
                r.setProperty("active", state)
                r.style().unpolish(r)
                r.style().polish(r)
                self.orb.mod_flags[m_t] = state
                if m_t == "Cursor Follow Orb":
                    self.orb.follow_cursor = state
                elif m_t == "High-DPI Screen Vision":
                    self.orb.see_screen = state
                self._update_counts()
                self._persist()

            sw.toggled.connect(_on_toggled)
            top_r.addWidget(sw)

            outer_r.addLayout(top_r)
            outer_r.addWidget(drawer)
            self.rows_lay.addWidget(row)
            self.module_rows.append((row, title.lower(), desc.lower(), cat, sw))
            self.switches.append(sw)

        self.rows_lay.addStretch()
        scroll.setWidget(cont)
        lay.addWidget(scroll)
        self.stack.addWidget(p0)

    def _set_state_filter(self, fkey):
        self._state_filter = fkey
        for k, btn in self.filter_pills.items():
            btn.setProperty("active", k == fkey)
            btn.style().unpolish(btn)
            btn.style().polish(btn)
        self._filter_modules()

    def _enable_visible(self):
        for row, _, _, _, sw in self.module_rows:
            if row.isVisible() and not sw.isChecked():
                sw.setChecked(True)

    def _filter_modules(self, cat=None):
        if cat is not None:
            self._active_cat = cat
        allowed_cats = _CAT_GROUPS.get(self._active_cat, {self._active_cat})
        q = self.search_in.text().lower().strip()
        for row, t, d, c, sw in self.module_rows:
            cat_ok = (allowed_cats is None or c in allowed_cats)
            q_ok = (not q or q in t or q in d or q in c.lower())
            st_ok = (self._state_filter == "all" or (self._state_filter == "on" and sw.isChecked()) or (self._state_filter == "off" and not sw.isChecked()))
            row.setVisible(cat_ok and q_ok and st_ok)
        self._update_counts()

    def _update_counts(self):
        vis = [m for m in self.module_rows if m[0].isVisible()]
        en = sum(1 for m in vis if m[4].isChecked())
        self.mod_count_lbl.setText(f"{len(vis)} modules  •  {en} enabled")

    def _build_theme_config_page(self):
        p1 = QWidget()
        l1 = QVBoxLayout(p1)
        l1.setContentsMargins(32, 10, 32, 26)
        l1.setSpacing(14)
        h1 = QLabel("Theme & Config Profiles")
        h1.setObjectName("pageHdr")
        l1.addWidget(h1)

        scroll = QScrollArea()
        scroll.setWidgetResizable(True)
        cont = QWidget()
        cont.setStyleSheet("background: transparent;")
        cl_outer = QVBoxLayout(cont)
        cl_outer.setContentsMargins(0, 0, 8, 0)
        cl_outer.setSpacing(14)

        c_pres = QFrame()
        c_pres.setObjectName("card")
        cpl = QVBoxLayout(c_pres)
        cpl.setContentsMargins(20, 16, 20, 16)
        cpl.setSpacing(10)
        cpl.addWidget(QLabel("1-Click Executor & Orb Theme Presets"))
        prow = QHBoxLayout()
        for pname, pdict in THEME_PRESETS.items():
            pb = QPushButton(pname)
            pb.setObjectName("ghostBtn")
            pb.setCursor(Qt.CursorShape.PointingHandCursor)
            pb.clicked.connect(lambda _, d=pdict: self._apply_preset_palette(d))
            prow.addWidget(pb)
        cpl.addLayout(prow)
        cl_outer.addWidget(c_pres)

        c_cols = QFrame()
        c_cols.setObjectName("card")
        ccl = QVBoxLayout(c_cols)
        ccl.setContentsMargins(20, 16, 20, 16)
        ccl.setSpacing(10)
        ccl.addWidget(QLabel("Full Executor & Clicky Color Customizer"))

        color_slots = [
            ("accent", "Accent & Clicky Orb Glow"),
            ("bg_main", "Executor Main Background"),
            ("bg_sidebar", "Left Sidebar Background"),
            ("bg_card", "Module Cards & Drawers"),
            ("border", "Card & Window Borders"),
            ("text_main", "Primary Headings & Text"),
        ]
        for ckey, clabel in color_slots:
            r_h = QHBoxLayout()
            lbl = QLabel(clabel)
            lbl.setFixedWidth(210)
            swatch = QLabel()
            swatch.setFixedSize(26, 26)
            cur_c = self.palette.get(ckey, "#7c5cff")
            swatch.setStyleSheet(f"background-color: {cur_c}; border: 1px solid #475569; border-radius: 8px;")
            inp = QLineEdit(cur_c)
            inp.setFixedWidth(110)
            inp.returnPressed.connect(lambda k=ckey, ed=inp: self._update_palette_key(k, ed.text().strip()))
            pick = QPushButton("Pick Color")
            pick.setObjectName("ghostBtn")
            pick.setCursor(Qt.CursorShape.PointingHandCursor)

            def _pick_slot(_, k=ckey):
                c = QColorDialog.getColor(QColor(self.palette[k]), self, f"Choose {k}")
                if c.isValid():
                    self._update_palette_key(k, c.name())

            pick.clicked.connect(_pick_slot)
            r_h.addWidget(lbl)
            r_h.addWidget(swatch)
            r_h.addWidget(inp)
            r_h.addWidget(pick)
            r_h.addStretch()
            ccl.addLayout(r_h)
            self.color_inputs[ckey] = inp
            self.color_swatches[ckey] = swatch


        skin_r = QHBoxLayout()
        skin_r.addWidget(QLabel("Orb Skin Selector:"))
        skin_cb = QComboBox()
        skin_cb.addItems(["Star Core", "Cyber Eye", "Reactor Ring", "Pixel Ghost"])
        skin_cb.setCurrentText(getattr(self.orb, "orb_skin", "Star Core"))
        skin_cb.currentTextChanged.connect(lambda t: (setattr(self.orb, "orb_skin", t), self.orb.update(), self._persist()))
        skin_r.addWidget(skin_cb)
        skin_r.addStretch()
        ccl.addLayout(skin_r)
        cur_sz = self.orb.width()
        self.size_lbl = QLabel(f"Clicky Orb Size: {cur_sz} px")
        ccl.addWidget(self.size_lbl)
        size_sl = QSlider(Qt.Orientation.Horizontal)
        size_sl.setRange(44, 96)
        size_sl.setValue(cur_sz)
        size_sl.valueChanged.connect(lambda v: (self.size_lbl.setText(f"Clicky Orb Size: {v} px"), self.orb.resize(v, v), self.orb.update(), self._persist()))
        ccl.addWidget(size_sl)
        cl_outer.addWidget(c_cols)

        c_prof = QFrame()
        c_prof.setObjectName("card")
        cpr = QVBoxLayout(c_prof)
        cpr.setContentsMargins(20, 16, 20, 16)
        cpr.setSpacing(10)
        cpr.addWidget(QLabel("Shareable Config System (.clicky Profiles)"))
        p_desc = QLabel("Export all your executor colors, orb size, custom aliases, and 278 module settings to a .clicky file to share with friends.")
        p_desc.setStyleSheet("color:#7c85a6; font-size:12px;")
        p_desc.setWordWrap(True)
        cpr.addWidget(p_desc)
        btn_row = QHBoxLayout()
        exp_b = QPushButton("Export .clicky Config")
        exp_b.setObjectName("primaryBtn")
        exp_b.setCursor(Qt.CursorShape.PointingHandCursor)

        def _export_cfg():
            path, _ = QFileDialog.getSaveFileName(self, "Export Clicky Config", os.path.join(os.environ["USERPROFILE"], "Desktop", "my_setup.clicky"), "Clicky Config (*.clicky)")
            if path:
                save_v30_state(self.orb, self.palette, self.orb.width(), custom_path=path)
                self.orb.signals.show_note.emit("Exported .clicky config!")

        exp_b.clicked.connect(_export_cfg)

        imp_b = QPushButton("Import .clicky Config")
        imp_b.setObjectName("ghostBtn")
        imp_b.setCursor(Qt.CursorShape.PointingHandCursor)

        def _import_cfg():
            path, _ = QFileDialog.getOpenFileName(self, "Import Clicky Config", os.path.join(os.environ["USERPROFILE"], "Desktop"), "Clicky Config (*.clicky *.json)")
            if path and os.path.exists(path):
                data = json.load(open(path, "r", encoding="utf-8"))
                if "palette" in data:
                    self._apply_preset_palette(data["palette"])
                if "orb_size" in data:
                    sz = int(data["orb_size"])
                    self.orb.resize(sz, sz)
                if "mod_flags" in data:
                    self.orb.mod_flags.update(data["mod_flags"])
                self._persist()
                self.orb.signals.show_note.emit("Imported .clicky config!")

        imp_b.clicked.connect(_import_cfg)
        rst_b = QPushButton("Reset Default Theme")
        rst_b.setObjectName("ghostBtn")
        rst_b.setCursor(Qt.CursorShape.PointingHandCursor)
        rst_b.clicked.connect(lambda: self._apply_preset_palette(DEFAULT_PALETTE))
        btn_row.addWidget(exp_b)
        btn_row.addWidget(imp_b)
        btn_row.addWidget(rst_b)
        btn_row.addStretch()
        cpr.addLayout(btn_row)
        cl_outer.addWidget(c_prof)
        cl_outer.addStretch()
        scroll.setWidget(cont)
        l1.addWidget(scroll)
        self.stack.addWidget(p1)

    def _build_voice_page(self):
        p2 = QWidget()
        l2 = QVBoxLayout(p2)
        l2.setContentsMargins(32, 10, 32, 26)
        l2.setSpacing(14)
        h2 = QLabel("Voice & Hotkeys")
        h2.setObjectName("pageHdr")
        l2.addWidget(h2)

        scroll = QScrollArea()
        scroll.setWidgetResizable(True)
        cont = QWidget()
        cont.setStyleSheet("background: transparent;")
        cl_wrap = QVBoxLayout(cont)
        cl_wrap.setContentsMargins(0, 0, 8, 0)

        card = QFrame()
        card.setObjectName("card")
        cl = QVBoxLayout(card)
        cl.setContentsMargins(20, 18, 20, 18)
        cl.setSpacing(12)

        cl.addWidget(QLabel("Companion Name (Changes UI & 'Hey [Name]' Wake Word)"))
        name_row = QHBoxLayout()
        self.name_in = QLineEdit(getattr(self.orb, "bot_name", "Clicky"))
        self.name_in.setPlaceholderText("e.g. Clicky, Jarvis, Nova, Atlas...")
        save_nm_b = QPushButton("Apply Name")
        save_nm_b.setObjectName("primaryBtn")
        save_nm_b.setCursor(Qt.CursorShape.PointingHandCursor)

        def _apply_bot_name():
            nm = self.name_in.text().strip() or "Clicky"
            self.orb.bot_name = nm
            self.brand_lbl.setText(nm)
            self.setWindowTitle(nm)
            self._persist()
            self.orb.signals.show_note.emit(f"Renamed to {nm}! Say 'Hey {nm}' to summon me.")

        save_nm_b.clicked.connect(_apply_bot_name)
        name_row.addWidget(self.name_in)
        name_row.addWidget(save_nm_b)
        cl.addLayout(name_row)

        wk_row = QHBoxLayout()
        wk_row.addWidget(QLabel("Hands-Free Siri Wake Word ('Hey Clicky')"))
        wk_row.addStretch()
        wk_sw = PillSwitch(checked=getattr(self.orb, "wake_enabled", True), win=self)
        wk_sw.toggled.connect(lambda v: (setattr(self.orb, "wake_enabled", v), self._persist()))
        wk_row.addWidget(wk_sw)
        cl.addLayout(wk_row)

        cl.addWidget(QLabel("Push-to-Talk Hotkey"))
        hk_box = QComboBox()
        hk_map = {
            "Backslash (\\)": 0xDC, "Backtick (`)": 0xC0, "F4 Key": 0x73,
            "F6 Key": 0x75, "F8 Key": 0x77, "Mouse Side Button 1": 0x05, "Mouse Side Button 2": 0x06
        }
        hk_box.addItems(list(hk_map.keys()))
        for label_k, vk_v in hk_map.items():
            if vk_v == getattr(self.orb, "hotkey_vk", 0xDC):
                hk_box.setCurrentText(label_k)
        hk_box.currentTextChanged.connect(lambda k: (setattr(self.orb, "hotkey_vk", hk_map.get(k, 0xDC)), self._persist()))
        cl.addWidget(hk_box)

        cl.addWidget(QLabel("Voice Persona"))
        v_box = QComboBox()
        v_box.addItems(list(_NEURAL_VOICES.keys()))
        cur_vp = getattr(self.orb, "voice_pref", "Kid (Ana Neural)")
        if cur_vp in _NEURAL_VOICES:
            v_box.setCurrentText(cur_vp)
        elif "Zira" in cur_vp:
            v_box.setCurrentIndex(3)
        v_box.currentTextChanged.connect(lambda t: (setattr(self.orb, "voice_pref", t), self._persist()))
        cl.addWidget(v_box)

        cur_rt = getattr(self.orb, "voice_rate", 2)
        self.rate_lbl = QLabel(f"Speech Rate: {cur_rt:+d}")
        cl.addWidget(self.rate_lbl)
        rate_sl = QSlider(Qt.Orientation.Horizontal)
        rate_sl.setRange(-2, 6)
        rate_sl.setValue(cur_rt)
        rate_sl.valueChanged.connect(lambda v: (self.rate_lbl.setText(f"Speech Rate: {v:+d}"), setattr(self.orb, "voice_rate", v), self._persist()))
        cl.addWidget(rate_sl)

        tv = QPushButton("Test Voice Output")
        tv.setObjectName("primaryBtn")
        tv.setCursor(Qt.CursorShape.PointingHandCursor)
        tv.clicked.connect(lambda: speak_text("Clicky voice calibration complete.", self.orb.voice_pref, self.orb.voice_rate))
        cl.addWidget(tv)

        mic_t_btn = QPushButton("Test & Play Back 3s Mic Recording")
        mic_t_btn.setObjectName("ghostBtn")
        mic_t_btn.setCursor(Qt.CursorShape.PointingHandCursor)

        def _test_mic_playback():
            self.orb.signals.show_note.emit("Recording 3s test... speak now!")

            def _run_t():
                tw = os.path.abspath(os.path.join(BASE_DIR, "mic_self_test.wav"))
                alias = f"clicky_test_{threading.get_ident()}"
                _wake_abort.set()
                try:
                    with _MIC_LOCK:
                        _winmm_cmd(f"close {alias}")
                        if _winmm_cmd(f"open new type waveaudio alias {alias}")[0] != 0:
                            self.orb.signals.show_note.emit("No microphone detected.")
                            return
                        _winmm_cmd(f"set {alias} time format ms bitspersample 16 channels 1 samplespersec 44100 bytespersec 88200 alignment 2")
                        _winmm_cmd(f"record {alias}")
                        time.sleep(3.0)
                        _winmm_cmd(f"stop {alias}")
                        _winmm_cmd(f'save {alias} "{tw}"')
                        _winmm_cmd(f"close {alias}")
                    rms = _wav_rms(tw)
                    self.orb.signals.show_note.emit(f"Playing back mic test (RMS {rms:.0f})...")
                    winsound.PlaySound(tw, winsound.SND_FILENAME)
                    winsound.PlaySound(None, 0)
                finally:
                    _wake_abort.clear()
                    if os.path.exists(tw):
                        try:
                            os.remove(tw)
                        except Exception:
                            pass

            threading.Thread(target=_run_t, daemon=True).start()

        mic_t_btn.clicked.connect(_test_mic_playback)
        cl.addWidget(mic_t_btn)

        cl_wrap.addWidget(card)
        cl_wrap.addStretch()
        scroll.setWidget(cont)
        l2.addWidget(scroll)
        self.stack.addWidget(p2)

    def _build_keys_page(self):
        p3 = QWidget()
        l3 = QVBoxLayout(p3)
        l3.setContentsMargins(32, 10, 32, 26)
        l3.setSpacing(14)
        h3 = QLabel("API Credentials")
        h3.setObjectName("pageHdr")
        l3.addWidget(h3)
        card = QFrame()
        card.setObjectName("card")
        cl = QVBoxLayout(card)
        cl.setContentsMargins(20, 18, 20, 18)
        cl.setSpacing(12)
        intro = QLabel("Paste your free Groq API key below to activate Clicky's voice transcription and 120B AI brain.")
        intro.setStyleSheet("color:#94a3b8; font-size:12px;")
        intro.setWordWrap(True)
        cl.addWidget(intro)
        cl.addWidget(QLabel("Groq API Key (Required)"))
        self.gk_ed = QLineEdit()
        self.gk_ed.setEchoMode(QLineEdit.EchoMode.Password)
        self.gk_ed.setPlaceholderText("gsk_...")
        if os.path.exists(GROQ_KEY_FILE):
            self.gk_ed.setText(open(GROQ_KEY_FILE, "r", encoding="utf-8").read().strip())
        cl.addWidget(self.gk_ed)
        cl.addWidget(QLabel("Gemini Vision Key (Optional — extra high-res screen vision)"))
        self.gm_ed = QLineEdit()
        self.gm_ed.setEchoMode(QLineEdit.EchoMode.Password)
        self.gm_ed.setPlaceholderText("AIza...")
        if os.path.exists(GEMINI_KEY_FILE):
            self.gm_ed.setText(open(GEMINI_KEY_FILE, "r", encoding="utf-8").read().strip())
        cl.addWidget(self.gm_ed)
        btn_r = QHBoxLayout()
        sk = QPushButton("Save Credentials")
        sk.setObjectName("primaryBtn")
        sk.setCursor(Qt.CursorShape.PointingHandCursor)
        sk.clicked.connect(self._save_keys)
        get_k = QPushButton("Get Free Groq Key")
        get_k.setObjectName("ghostBtn")
        get_k.setCursor(Qt.CursorShape.PointingHandCursor)
        get_k.clicked.connect(lambda: webbrowser.open("https://console.groq.com/keys"))
        btn_r.addWidget(sk)
        wiz_b = QPushButton("Run Setup Wizard")
        wiz_b.setObjectName("ghostBtn")
        wiz_b.clicked.connect(lambda: WelcomeWizardDialog(self).exec())
        btn_r.addWidget(wiz_b)
        btn_r.addWidget(get_k)
        btn_r.addStretch()
        cl.addLayout(btn_r)
        l3.addWidget(card)
        l3.addStretch()
        self.stack.addWidget(p3)

    def _build_console_page(self):
        p4 = QWidget()
        l4 = QVBoxLayout(p4)
        l4.setContentsMargins(32, 10, 32, 26)
        l4.setSpacing(12)
        h4 = QLabel("Live Console")
        h4.setObjectName("pageHdr")
        l4.addWidget(h4)
        self.feed = QTextEdit()
        self.feed.setReadOnly(True)
        self.feed.setPlaceholderText("Command history and responses appear here...")
        l4.addWidget(self.feed)
        row = QHBoxLayout()
        self.cmd_in = QLineEdit()
        self.cmd_in.setPlaceholderText("Enter a command or custom alias (e.g., 'open Steam', 'volume up', 'play chess')...")
        self.cmd_in.returnPressed.connect(self._run_txt)
        sb = QPushButton("Execute")
        sb.setObjectName("primaryBtn")
        sb.setCursor(Qt.CursorShape.PointingHandCursor)
        sb.clicked.connect(self._run_txt)
        row.addWidget(self.cmd_in)
        row.addWidget(sb)
        l4.addLayout(row)
        self.stack.addWidget(p4)

    def _build_memory_page(self):
        p5 = QWidget()
        l5 = QVBoxLayout(p5)
        l5.setContentsMargins(32, 10, 32, 26)
        l5.setSpacing(12)
        h5 = QLabel("Memory Vault")
        h5.setObjectName("pageHdr")
        l5.addWidget(h5)
        self.mlist = QListWidget()
        self._ref_mem()
        l5.addWidget(self.mlist)
        row = QHBoxLayout()
        self.mem_in = QLineEdit()
        self.mem_in.setPlaceholderText("Add a permanent memory entry...")
        add_b = QPushButton("Add Entry")
        add_b.setObjectName("primaryBtn")
        add_b.clicked.connect(self._add_mem)
        del_b = QPushButton("Remove Selected")
        del_b.setObjectName("ghostBtn")
        del_b.clicked.connect(self._del_mem)
        row.addWidget(self.mem_in)
        row.addWidget(add_b)
        row.addWidget(del_b)
        l5.addLayout(row)
        self.stack.addWidget(p5)

    def _build_bond_page(self):
        p6 = QWidget()
        l6 = QVBoxLayout(p6)
        l6.setContentsMargins(32, 10, 32, 26)
        l6.setSpacing(14)
        h6 = QLabel("Friendship & Mood Perks")
        h6.setObjectName("pageHdr")
        l6.addWidget(h6)
        card = QFrame()
        card.setObjectName("card")
        cl = QVBoxLayout(card)
        cl.setContentsMargins(20, 18, 20, 18)
        cl.setSpacing(12)
        top_r = QHBoxLayout()
        top_r.addWidget(QLabel("Enable Friendship & Mood Mode"))
        top_r.addStretch()
        bond_sw = PillSwitch(checked=self.orb.bond.get("enabled", True), win=self)
        bond_sw.toggled.connect(lambda v: (self.orb.bond.update({"enabled": v}), save_bond(self.orb.bond), self.orb.update()))
        top_r.addWidget(bond_sw)
        cl.addLayout(top_r)
        lvl, prog, btitle, ea_code = get_bond_level_info(self.orb.bond.get("xp", 35))
        lbl_b = QLabel(f"Bond Level {lvl}  •  {btitle}  ({self.orb.bond.get('xp', 35)} XP)")
        lbl_b.setStyleSheet("font-size:15px; font-weight:700;")
        cl.addWidget(lbl_b)
        pbar = QProgressBar()
        pbar.setRange(0, 50)
        pbar.setValue(prog)
        pbar.setTextVisible(False)
        pbar.setFixedHeight(10)
        pbar.setStyleSheet(f"QProgressBar {{ background:{self.palette['bg_main']}; border-radius:5px; }} QProgressBar::chunk {{ background:{self.palette['accent']}; border-radius:5px; }}")
        cl.addWidget(pbar)
        cl.addWidget(QLabel("Clicky Mood Personality"))
        mood_row = QHBoxLayout()
        for m_name in ["Hyped", "Zen", "Playful", "Overdrive"]:
            mb = QPushButton(m_name)
            mb.setObjectName("ghostBtn")
            mb.setCursor(Qt.CursorShape.PointingHandCursor)
            mb.clicked.connect(lambda _, mn=m_name: (self.orb.bond.update({"mood": mn}), save_bond(self.orb.bond), self.orb.update(), self.orb.signals.show_note.emit(f"Mood set to {mn}!")))
            mood_row.addWidget(mb)
        cl.addLayout(mood_row)
        perk_box = QFrame()
        perk_box.setObjectName("drawerBox")
        pl = QVBoxLayout(perk_box)
        pl.setContentsMargins(14, 12, 14, 12)
        pl.addWidget(QLabel("Unlocked Perks & Public Release Early Access Pass:"))
        perks_txt = QLabel(f"• Lv.1: Dynamic Mood Aura Colors\n• Lv.2: Custom Multi-Step Voice Routines\n• Lv.3+: Early Access Next-Update Pass Code:  {ea_code}")
        perks_txt.setStyleSheet("color:#94a3b8; font-size:12px;")
        pl.addWidget(perks_txt)
        cl.addWidget(perk_box)
        l6.addWidget(card)
        l6.addStretch()
        self.stack.addWidget(p6)

    def _build_macros_page(self):
        p7 = QWidget()
        l7 = QVBoxLayout(p7)
        l7.setContentsMargins(32, 10, 32, 26)
        l7.setSpacing(14)
        h7 = QLabel("Multi-Step Macros & Routines")
        h7.setObjectName("pageHdr")
        l7.addWidget(h7)
        card = QFrame()
        card.setObjectName("card")
        cl = QVBoxLayout(card)
        cl.setContentsMargins(20, 18, 20, 18)
        cl.setSpacing(10)
        self.mac_list = QListWidget()

        def _ref_macs():
            self.mac_list.clear()
            for m in self.orb.bond.get("macros", []):
                self.mac_list.addItem(f"Trigger: '{m['trigger']}'   ->   {' + '.join(m['steps'])}")

        _ref_macs()
        cl.addWidget(self.mac_list)
        add_r = QHBoxLayout()
        trig_in = QLineEdit()
        trig_in.setPlaceholderText("Voice trigger (e.g. 'stream mode')")
        steps_in = QLineEdit()
        steps_in.setPlaceholderText("Comma-separated commands (e.g. 'open Discord, open Steam, volume up')")
        add_m = QPushButton("Add Routine")
        add_m.setObjectName("primaryBtn")
        del_m = QPushButton("Delete Selected")
        del_m.setObjectName("ghostBtn")

        def _add_routine():
            t = trig_in.text().strip().lower()
            st = [s.strip() for s in steps_in.text().split(",") if s.strip()]
            if t and st:
                self.orb.bond.setdefault("macros", []).append({"trigger": t, "steps": st})
                save_bond(self.orb.bond)
                trig_in.clear()
                steps_in.clear()
                _ref_macs()

        def _del_routine():
            idx = self.mac_list.currentRow()
            macs = self.orb.bond.get("macros", [])
            if 0 <= idx < len(macs):
                macs.pop(idx)
                save_bond(self.orb.bond)
                _ref_macs()

        add_m.clicked.connect(_add_routine)
        del_m.clicked.connect(_del_routine)
        add_r.addWidget(trig_in)
        add_r.addWidget(steps_in)
        add_r.addWidget(add_m)
        add_r.addWidget(del_m)
        cl.addLayout(add_r)
        st_row = QHBoxLayout()
        st_row.addWidget(QLabel("Launch Clicky Automatically on Windows Startup"))
        st_row.addStretch()
        st_sw = PillSwitch(checked=is_windows_startup_enabled(), win=self)
        st_sw.toggled.connect(set_windows_startup)
        st_row.addWidget(st_sw)
        cl.addLayout(st_row)
        l7.addWidget(card)
        l7.addStretch()
        self.stack.addWidget(p7)

    def _build_tasks_page(self):
        p8 = QWidget()
        l8 = QVBoxLayout(p8)
        l8.setContentsMargins(32, 10, 32, 26)
        l8.setSpacing(14)
        h8 = QLabel("Tasks & Auto-Scheduler")
        h8.setObjectName("pageHdr")
        l8.addWidget(h8)
        card = QFrame()
        card.setObjectName("card")
        cl = QVBoxLayout(card)
        cl.setContentsMargins(20, 18, 20, 18)
        cl.setSpacing(10)
        self.task_list = QListWidget()

        def _ref_tasks():
            self.task_list.clear()
            for t in load_tasks():
                mark = "✓" if t.get("done") else "○"
                self.task_list.addItem(f"{mark}  [{t.get('due_label','Anytime')}]   {t.get('title','')}")

        self._ref_tasks = _ref_tasks
        _ref_tasks()
        cl.addWidget(self.task_list)
        add_r = QHBoxLayout()
        t_in = QLineEdit()
        t_in.setPlaceholderText("Task name (e.g. 'Publish Clicky website')...")
        mins_in = QLineEdit()
        mins_in.setPlaceholderText("Mins (optional, e.g. 15)")
        mins_in.setFixedWidth(155)
        add_b = QPushButton("Add Task")
        add_b.setObjectName("primaryBtn")

        def _add_t():
            nm = t_in.text().strip()
            if not nm:
                return
            m_txt = mins_in.text().strip()
            due_ts, due_lbl = None, "Unscheduled"
            if m_txt.isdigit():
                due_ts = time.time() + int(m_txt) * 60
                due_lbl = time.strftime("%I:%M %p", time.localtime(due_ts))
            add_task_item(nm, due_ts, due_lbl)
            t_in.clear()
            mins_in.clear()
            _ref_tasks()

        add_b.clicked.connect(_add_t)
        add_r.addWidget(t_in)
        add_r.addWidget(mins_in)
        add_r.addWidget(add_b)
        cl.addLayout(add_r)
        act_r = QHBoxLayout()
        done_b = QPushButton("Complete Selected (+15 XP)")
        done_b.setObjectName("primaryBtn")

        def _done_t():
            idx = self.task_list.currentRow()
            items = load_tasks()
            if 0 <= idx < len(items):
                items[idx]["done"] = True
                save_tasks(items)
                self.orb.bond["xp"] = int(self.orb.bond.get("xp", 35)) + 15
                save_bond(self.orb.bond)
                _ref_tasks()
                self.orb.signals.show_note.emit("Task crushed! +15 Friendship XP!")

        done_b.clicked.connect(_done_t)
        auto_b = QPushButton("Auto-Schedule All")
        auto_b.setObjectName("ghostBtn")

        def _auto_sched():
            items = load_tasks()
            base_t = time.time() + 1800
            cnt = 0
            for t in items:
                if not t.get("done") and not t.get("due_ts"):
                    t["due_ts"] = base_t + cnt * 1800
                    t["due_label"] = time.strftime("%I:%M %p", time.localtime(t["due_ts"]))
                    cnt += 1
            save_tasks(items)
            _ref_tasks()
            self.orb.signals.show_note.emit(f"Auto-scheduled {cnt} focus blocks!")

        auto_b.clicked.connect(_auto_sched)
        del_b = QPushButton("Clear Completed")
        del_b.setObjectName("ghostBtn")
        del_b.clicked.connect(lambda: (save_tasks([t for t in load_tasks() if not t.get("done")]), _ref_tasks()))
        act_r.addWidget(done_b)
        act_r.addWidget(auto_b)
        act_r.addWidget(del_b)
        act_r.addStretch()
        cl.addLayout(act_r)
        l8.addWidget(card)
        l8.addStretch()
        self.stack.addWidget(p8)

    def _build_creator_hud_page(self):
        p9 = QWidget()
        l9 = QVBoxLayout(p9)
        l9.setContentsMargins(32, 10, 32, 26)
        l9.setSpacing(14)
        h9 = QLabel("Creator Suite, Telemetry HUD & Snippets")
        h9.setObjectName("pageHdr")
        l9.addWidget(h9)
        card = QFrame()
        card.setObjectName("card")
        cl = QVBoxLayout(card)
        cl.setContentsMargins(20, 18, 20, 18)
        cl.setSpacing(10)
        hud_r = QHBoxLayout()
        hud_r.addWidget(QLabel("Floating Live System Telemetry HUD (CPU / RAM / Ping)"))
        hud_r.addStretch()
        hud_sw = PillSwitch(checked=getattr(self.orb, "hud_enabled", False), win=self)

        def _t_hud(v):
            self.orb.hud_enabled = v
            self._persist()
            if v:
                self.orb.hud._tick()
            else:
                self.orb.hud.hide()

        hud_sw.toggled.connect(_t_hud)
        hud_r.addWidget(hud_sw)
        cl.addLayout(hud_r)
        cl.addWidget(QLabel("Featured Executor Theme Presets (1-Click Apply)"))
        th_row = QHBoxLayout()
        for t_name, t_pal in FEATURED_THEMES.items():
            tb = QPushButton(t_name.split(" ")[0])
            tb.setObjectName("ghostBtn")
            tb.setCursor(Qt.CursorShape.PointingHandCursor)
            tb.clicked.connect(lambda _, npal=t_pal, nm=t_name: (self._apply_preset_palette(npal), self.orb.signals.show_note.emit(f"Applied {nm} theme!")))
            th_row.addWidget(tb)
        cl.addLayout(th_row)
        cl.addWidget(QLabel("Quick Code & Chat Snippet Vault (Click to Copy)"))
        self.snip_list = QListWidget()

        def _ref_snips():
            self.snip_list.clear()
            for s in load_snippets():
                self.snip_list.addItem(f"[{s['name']}]   {s['text']}")

        _ref_snips()
        self.snip_list.itemClicked.connect(lambda it: (QApplication.clipboard().setText(it.text().split("]", 1)[-1].strip()), self.orb.signals.show_note.emit("Snippet copied to clipboard!")))
        cl.addWidget(self.snip_list)
        sr = QHBoxLayout()
        sn_nm = QLineEdit()
        sn_nm.setPlaceholderText("Snippet label (e.g. 'Build CMD')")
        sn_nm.setFixedWidth(160)
        sn_tx = QLineEdit()
        sn_tx.setPlaceholderText("Text or command to copy on click...")
        sn_add = QPushButton("Save Snippet")
        sn_add.setObjectName("primaryBtn")
        sn_del = QPushButton("Delete Selected")
        sn_del.setObjectName("ghostBtn")

        def _add_snip():
            if sn_nm.text().strip() and sn_tx.text().strip():
                items = load_snippets()
                items.append({"name": sn_nm.text().strip(), "text": sn_tx.text().strip()})
                save_snippets(items)
                sn_nm.clear()
                sn_tx.clear()
                _ref_snips()

        def _del_snip():
            idx = self.snip_list.currentRow()
            items = load_snippets()
            if 0 <= idx < len(items):
                items.pop(idx)
                save_snippets(items)
                _ref_snips()

        sn_add.clicked.connect(_add_snip)
        sn_del.clicked.connect(_del_snip)
        sr.addWidget(sn_nm)
        sr.addWidget(sn_tx)
        sr.addWidget(sn_add)
        sr.addWidget(sn_del)
        cl.addLayout(sr)
        l9.addWidget(card)
        l9.addStretch()
        self.stack.addWidget(p9)

    def _build_updates_page(self):
        p10 = QWidget()
        l10 = QVBoxLayout(p10)
        l10.setContentsMargins(32, 10, 32, 26)
        l10.setSpacing(14)
        h10 = QLabel("Updates & Level 3+ Early Access Unlocker")
        h10.setObjectName("pageHdr")
        l10.addWidget(h10)
        card = QFrame()
        card.setObjectName("card")
        cl = QVBoxLayout(card)
        cl.setContentsMargins(20, 18, 20, 18)
        cl.setSpacing(12)
        _, _, _, ea_code = get_bond_level_info(self.orb.bond.get("xp", 35))
        cl.addWidget(QLabel(f"Installed Build: Clicky Release {APP_VERSION} (Made by Zerkz)   •   Your EA Pass: {ea_code}"))
        self.upd_status = QLabel(f"Current version: v{APP_VERSION}. Click 'Check Live Updates' to sync with clicky-zerkz.netlify.app")
        self.upd_status.setStyleSheet("color:#94a3b8; font-size:12px;")
        self.upd_status.setWordWrap(True)
        cl.addWidget(self.upd_status)
        self._upd_url = ""
        r1 = QHBoxLayout()
        chk_b = QPushButton("Check Live Updates")
        chk_b.setObjectName("primaryBtn")
        self.inst_upd_b = QPushButton("Install Update & Relaunch")
        self.inst_upd_b.setObjectName("primaryBtn")
        self.inst_upd_b.setVisible(False)

        def _chk_upd():
            try:
                req = urllib.request.Request(UPDATE_MANIFEST_URL + "/version.json", headers={"User-Agent": "Clicky/8.0"})
                with urllib.request.urlopen(req, timeout=6) as r:
                    data = json.loads(r.read().decode("utf-8"))
                rver = str(data.get("version", APP_VERSION))
                self._upd_url = str(data.get("download_url", ""))
                rtup = tuple(int(x) for x in re.findall(r"\d+", rver)[:3])
                ltup = tuple(int(x) for x in re.findall(r"\d+", APP_VERSION)[:3])
                if rtup > ltup and self._upd_url:
                    self.upd_status.setText(f"New Update v{rver} available! {data.get('notes', '')}")
                    self.inst_upd_b.setVisible(True)
                else:
                    self.upd_status.setText(f"Up to date on Clicky v{APP_VERSION} — {data.get('notes', 'Latest build!')}")
                    self.inst_upd_b.setVisible(False)
            except Exception:
                self.upd_status.setText(f"You are on Clicky Release {APP_VERSION} (Latest Build)!")

        def _do_self_update():
            if not self._upd_url:
                return
            if not getattr(sys, "frozen", False):
                self.upd_status.setText("Running from .pyw source — run build_now.py to update Clicky.exe!")
                return
            self.inst_upd_b.setEnabled(False)
            self.upd_status.setText("Downloading update...")
            def _dl():
                try:
                    import zipfile
                    tmp_dl = os.path.join(os.environ.get("TEMP", BASE_DIR), "Clicky_upd_pkg")
                    new_exe = os.path.join(os.environ.get("TEMP", BASE_DIR), "Clicky_new.exe")
                    req = urllib.request.Request(self._upd_url, headers={"User-Agent": "Clicky/8.0"})
                    with urllib.request.urlopen(req, timeout=45) as resp:
                        open(tmp_dl, "wb").write(resp.read())
                    if self._upd_url.lower().endswith(".zip"):
                        with zipfile.ZipFile(tmp_dl, "r") as zf:
                            for nm in zf.namelist():
                                if nm.lower().endswith(".exe"):
                                    open(new_exe, "wb").write(zf.read(nm))
                                    break
                    else:
                        shutil.copy2(tmp_dl, new_exe)
                    cur_exe = sys.executable
                    bat = os.path.join(os.environ.get("TEMP", BASE_DIR), "clicky_swap.bat")
                    open(bat, "w", encoding="utf-8").write(f'@echo off\r\ntimeout /t 2 /nobreak >nul\r\nmove /y "{new_exe}" "{cur_exe}"\r\nstart "" "{cur_exe}"\r\ndel "%~f0"\r\n')
                    subprocess.Popen(["cmd", "/c", bat], creationflags=0x08000000)
                    QTimer.singleShot(200, QApplication.quit)
                except Exception as ex:
                    self.orb.signals.show_note.emit(f"Update error: {ex}")
            threading.Thread(target=_dl, daemon=True).start()

        chk_b.clicked.connect(_chk_upd)
        self.inst_upd_b.clicked.connect(_do_self_update)
        site_b = QPushButton("Open Official Website")
        site_b.setObjectName("ghostBtn")
        site_b.clicked.connect(lambda: webbrowser.open(UPDATE_MANIFEST_URL))
        r1.addWidget(chk_b)
        r1.addWidget(self.inst_upd_b)
        r1.addWidget(site_b)
        r1.addStretch()
        cl.addLayout(r1)
        l10.addWidget(card)
        l10.addStretch()
        self.stack.addWidget(p10)

    def _build_pro_tools_page(self):
        p11 = QWidget()
        l11 = QVBoxLayout(p11)
        l11.setContentsMargins(32, 10, 32, 26)
        l11.setSpacing(14)
        h11 = QLabel("Pro Gaming Tools & Trophy Showcase")
        h11.setObjectName("pageHdr")
        l11.addWidget(h11)
        scroll11 = QScrollArea()
        scroll11.setWidgetResizable(True)
        cont11 = QWidget()
        cont11.setStyleSheet("background: transparent;")
        cl11_wrap = QVBoxLayout(cont11)
        cl11_wrap.setContentsMargins(0, 0, 8, 0)
        card = QFrame()
        card.setObjectName("card")
        cl = QVBoxLayout(card)
        cl.setContentsMargins(20, 18, 20, 18)
        cl.setSpacing(10)

        afk_r = QHBoxLayout()
        afk_r.addWidget(QLabel("Anti-AFK Mode (Subtle Periodic Cursor Nudge)"))
        afk_r.addStretch()
        afk_sw = PillSwitch(checked=getattr(self.orb, "anti_afk", False), win=self)
        afk_sw.toggled.connect(lambda v: (setattr(self.orb, "anti_afk", v), self._persist()))
        afk_r.addWidget(afk_sw)
        cl.addLayout(afk_r)
        clip_r = QHBoxLayout()
        clip_r.addWidget(QLabel("Instant Replay Clipper (Last 30s + Game Audio)"))
        clip_r.addStretch()
        clip_sw = PillSwitch(checked=getattr(self.orb, "clip_enabled", True), win=self)
        def _t_clip(v):
            self.orb.clip_enabled = v
            self._persist()
            if v:
                self.orb.replay_mgr.start()
                self.orb.signals.show_note.emit("Replay Clipper ON (30s rolling buffer)!")
            else:
                self.orb.replay_mgr.stop()
                self.orb.signals.show_note.emit("Replay Clipper OFF.")
        clip_sw.toggled.connect(_t_clip)
        clip_r.addWidget(clip_sw)
        cl.addLayout(clip_r)
        gonly_r = QHBoxLayout()
        gonly_r.addWidget(QLabel("Game-Only Smart Filter (Auto-Record & Clip Gameplay Only)"))
        gonly_r.addStretch()
        gonly_sw = PillSwitch(checked=getattr(self.orb, "game_only_clip", True), win=self)
        gonly_sw.toggled.connect(lambda v: (setattr(self.orb, "game_only_clip", v), self._persist(), self.orb.signals.show_note.emit("Game-Only Filter ON!" if v else "Game-Only Filter OFF (clips anything)")))
        gonly_r.addWidget(gonly_sw)
        cl.addLayout(gonly_r)
        cmic_r = QHBoxLayout()
        cmic_r.addWidget(QLabel("Record My Mic in Clips (Mix Voice + Game Audio)"))
        cmic_r.addStretch()
        cmic_sw = PillSwitch(checked=getattr(self.orb, "clip_mic_enabled", True), win=self)
        def _t_cmic(v):
            self.orb.clip_mic_enabled = v
            self._persist()
            if self.orb.clip_enabled:
                threading.Thread(target=lambda: (self.orb.replay_mgr.stop(), self.orb.replay_mgr.start()), daemon=True).start()
        cmic_sw.toggled.connect(_t_cmic)
        cmic_r.addWidget(cmic_sw)
        cl.addLayout(cmic_r)

        xh_r = QHBoxLayout()
        xh_r.addWidget(QLabel("FPS Crosshair Reticle Overlay (Alt+X)"))
        xh_r.addStretch()
        xh_sw = PillSwitch(checked=getattr(self.orb, "crosshair_enabled", False), win=self)
        xh_sw.toggled.connect(lambda v: (setattr(self.orb, "crosshair_enabled", v), self.orb.crosshair_ov.sync_state(), self._persist()))
        xh_r.addWidget(xh_sw)
        cl.addLayout(xh_r)

        sb_r = QHBoxLayout()
        sb_r.addWidget(QLabel("Voice Soundboard:"))
        for s_lbl in ("airhorn", "boom", "rimshot", "levelup"):
            sb_b = QPushButton(s_lbl.title())
            sb_b.setObjectName("ghostBtn")
            sb_b.clicked.connect(lambda _, nm=s_lbl: play_soundboard(nm))
            sb_r.addWidget(sb_b)
        sb_fld = QPushButton("Soundboard Folder")
        sb_fld.setObjectName("ghostBtn")
        sb_fld.clicked.connect(lambda: (init_soundboard(), os.startfile(SOUNDBOARD_DIR)))
        cv_b = QPushButton("Clipboard Vault (Alt+V)")
        cv_b.setObjectName("ghostBtn")
        cv_b.clicked.connect(self.orb.clip_vault.toggle_open)
        sb_r.addWidget(sb_fld)
        sb_r.addWidget(cv_b)
        sb_r.addStretch()
        cl.addLayout(sb_r)



        clip_btn_r = QHBoxLayout()
        save_clip_b = QPushButton("Save 30s Clip Now (Alt+G)")
        save_clip_b.setObjectName("primaryBtn")
        def _save_clip_btn():
            self.orb.signals.show_note.emit("Saving last 30s clip...")
            def _bg_c():
                out_p, msg = self.orb.replay_mgr.save_clip(30)
                if out_p:
                    play_clicky_sfx("done", self.orb)
                    unlock_trophy("clip_lord", self.orb)
                self.orb.signals.show_note.emit(msg)
            threading.Thread(target=_bg_c, daemon=True).start()
        save_clip_b.clicked.connect(_save_clip_btn)

        open_clips_b = QPushButton("Open Clips Folder")
        open_clips_b.setObjectName("ghostBtn")
        open_clips_b.clicked.connect(lambda: (os.makedirs(CLIPS_DIR, exist_ok=True), os.startfile(CLIPS_DIR)))
        clip_btn_r.addWidget(save_clip_b)
        edit_clips_b = QPushButton("Open Clip Editor")
        edit_clips_b.setObjectName("ghostBtn")
        edit_clips_b.clicked.connect(lambda: self.orb._gui_bridge.req_clip_editor.emit())
        clip_btn_r.addWidget(edit_clips_b)
        clip_btn_r.addWidget(open_clips_b)
        clip_btn_r.addStretch()
        cl.addLayout(clip_btn_r)


        btn_r = QHBoxLayout()
        lsr_b = QPushButton("Toggle Screen Laser Pen (Alt+L)")
        lsr_b.setObjectName("primaryBtn")
        lsr_b.clicked.connect(lambda: (self.orb.signals.toggle_laser.emit(), unlock_trophy("laser_pro", self.orb), self._ref_trophies()))

        pin_b = QPushButton("Pin Window Always-on-Top (2.5s)")
        pin_b.setObjectName("ghostBtn")

        def _pin_delayed():
            self.orb.signals.show_note.emit("Click the window you want to pin within 2.5s...")

            def _do_pin():
                t, pinned = toggle_pin_foreground_window()
                if t:
                    if pinned:
                        unlock_trophy("pin_master", self.orb)
                    self.orb.signals.show_note.emit(f"{'Pinned' if pinned else 'Unpinned'} {t}!")
                    self._ref_trophies()
                else:
                    self.orb.signals.show_note.emit("Focus another app window first!")

            QTimer.singleShot(2500, _do_pin)

        pin_b.clicked.connect(_pin_delayed)

        amb_b = QPushButton("Toggle Focus Ambient Audio")
        amb_b.setObjectName("ghostBtn")
        amb_b.clicked.connect(lambda: (toggle_focus_ambient(vol_pct=self.orb.mod_values.get("Focus Ambient Rain Audio", 35)), unlock_trophy("zen_focus", self.orb), self._ref_trophies()))

        dl_b = QPushButton("Clean Downloads Folder")
        dl_b.setObjectName("ghostBtn")
        dl_b.clicked.connect(lambda: (self.orb.signals.show_note.emit(f"Sorted {organize_downloads_folder()} files!"), unlock_trophy("clean_desk", self.orb), self._ref_trophies()))

        btn_r.addWidget(lsr_b)
        btn_r.addWidget(pin_b)
        btn_r.addWidget(amb_b)
        btn_r.addWidget(dl_b)
        btn_r.addStretch()
        cl.addLayout(btn_r)


        rpc_r = QHBoxLayout()
        rpc_r.addWidget(QLabel("Discord Rich Presence"))
        self.rpc_status_lbl = QLabel(getattr(self.orb, "rpc_status", "Idle"))
        self.rpc_status_lbl.setStyleSheet("color:#94a3b8; font-size:12px;")
        self.rpc_cid_in = QLineEdit(getattr(self.orb, "discord_client_id", ""))
        self.rpc_cid_in.setPlaceholderText("Discord App Client ID (18-19 digits)")
        self.rpc_cid_in.setFixedWidth(220)
        rpc_save_b = QPushButton("Apply ID")
        rpc_save_b.setObjectName("ghostBtn")
        def _save_rpc_id():
            val = self.rpc_cid_in.text().strip()
            self.orb.discord_client_id = val
            self._persist()
            self.orb.signals.show_note.emit("Saved Discord App ID! Connecting...")
        rpc_save_b.clicked.connect(_save_rpc_id)
        rpc_dev_b = QPushButton("Get App ID")
        rpc_dev_b.setObjectName("ghostBtn")
        rpc_dev_b.clicked.connect(lambda: webbrowser.open("https://discord.com/developers/applications"))
        rpc_sw = PillSwitch(checked=self.orb.mod_flags.get("Discord Rich Presence", True), win=self)
        rpc_sw.toggled.connect(lambda v: (self.orb.mod_flags.__setitem__("Discord Rich Presence", v), self._persist()))
        rpc_r.addWidget(self.rpc_status_lbl)
        rpc_r.addStretch()
        rpc_r.addWidget(self.rpc_cid_in)
        rpc_r.addWidget(rpc_save_b)
        rpc_r.addWidget(rpc_dev_b)
        rpc_r.addWidget(rpc_sw)
        cl.addLayout(rpc_r)
        self._rpc_ui_tm = QTimer(self)
        self._rpc_ui_tm.timeout.connect(lambda: self.rpc_status_lbl.setText(getattr(self.orb, "rpc_status", "")))
        self._rpc_ui_tm.start(2000)

        cl.addWidget(QLabel("Unlocked Achievements & Trophies"))
        self.tr_list = QListWidget()

        def _ref_trophies():
            self.tr_list.clear()
            unlocked = load_trophies()
            for tid, tname, tdesc in ALL_TROPHIES:
                badge = "[UNLOCKED]" if tid in unlocked else "[LOCKED]"
                self.tr_list.addItem(f"{badge}  {tname} — {tdesc}")

        self._ref_trophies = _ref_trophies
        _ref_trophies()
        cl.addWidget(self.tr_list)
        cl11_wrap.addWidget(card)
        cl11_wrap.addStretch()
        scroll11.setWidget(cont11)
        l11.addWidget(scroll11)
        self.stack.addWidget(p11)

    def _ref_mem(self):
        self.mlist.clear()
        for m in load_memory():
            self.mlist.addItem(m)

    def _add_mem(self):
        t = self.mem_in.text().strip()
        if t:
            add_memory_fact(t)
            self.mem_in.clear()
            self._ref_mem()

    def _del_mem(self):
        r = self.mlist.currentRow()
        if r >= 0:
            f = load_memory()
            if r < len(f):
                f.pop(r)
                save_memory(f)
                self._ref_mem()

    def _run_txt(self):
        txt = self.cmd_in.text().strip()
        if not txt:
            return
        self.cmd_in.clear()
        self.feed.append(f'<b style="color:#94a3b8;">User:</b> {txt}')

        def _w():
            ans = self.orb._execute_command(txt)
            self.orb.signals.console_reply.emit(f'<b style="color:{self.palette["accent"]};">{self.orb.bot_name}:</b> {ans}')
            self.orb.signals.show_note.emit(ans)
            if self.orb.mod_flags.get("Neural TTS Replies", True):
                speak_text(ans, self.orb.voice_pref, self.orb.voice_rate)

        threading.Thread(target=_w, daemon=True).start()

    def _save_keys(self):
        if self.gk_ed.text().strip():
            open(GROQ_KEY_FILE, "w", encoding="utf-8").write(self.gk_ed.text().strip())
        if self.gm_ed.text().strip():
            open(GEMINI_KEY_FILE, "w", encoding="utf-8").write(self.gm_ed.text().strip())
        self.top_pill.setText(_get_sys_telemetry())
        self.feed.append(f'<b style="color:{self.palette["accent"]};">Clicky:</b> Credentials saved.')
        self.orb.signals.show_note.emit("API Credentials saved!")


if __name__ == "__main__":
    try:
        ctypes.windll.shcore.SetProcessDpiAwareness(2)
    except Exception:
        pass
    app = QApplication(sys.argv)
    app.setQuitOnLastWindowClosed(False)
    orb = ClickyOrb()
    orb.show()
    studio = ClickyStudioWindow(orb)
    studio.show()
    studio.raise_()
    studio.activateWindow()
    orb.open_settings_panel = lambda: (studio.show(), studio.raise_(), studio.activateWindow())

    _tpix = QPixmap(64, 64)
    _tpix.fill(Qt.GlobalColor.transparent)
    _tp = QPainter(_tpix)
    _tp.setRenderHint(QPainter.RenderHint.Antialiasing)
    _tp.setBrush(QBrush(QColor(139, 92, 246)))
    _tp.setPen(Qt.PenStyle.NoPen)
    _tp.drawEllipse(8, 8, 48, 48)
    _tp.setBrush(QBrush(QColor(255, 255, 255)))
    _tp.drawEllipse(22, 22, 20, 20)
    _tp.end()
    tray = QSystemTrayIcon(QIcon(_tpix), app)
    tm = QMenu()
    tm.addAction("Open Clicky Studio").triggered.connect(lambda: (studio.show(), studio.raise_(), studio.activateWindow()))
    tm.addAction("Command Palette (Alt+Space)").triggered.connect(studio.palette_popup.toggle_open)
    tm.addAction("Inject / Eject Orb").triggered.connect(studio._toggle_inject)
    tm.addAction("Quit Clicky").triggered.connect(QApplication.quit)
    tray.setContextMenu(tm)
    tray.activated.connect(lambda r: (studio.show(), studio.raise_()) if r == QSystemTrayIcon.ActivationReason.Trigger else None)
    tray.show()

    _was_down = False
    _was_pal = False

    def _poll_hotkey():
        global _was_down, _was_pal
        u = ctypes.windll.user32
        vk = getattr(orb, "hotkey_vk", 0xDC)
        is_down = bool(u.GetAsyncKeyState(vk) & 0x8000)
        if is_down and not _was_down:
            if orb.state == "idle":
                orb.start_listening(from_wake=False)
            elif orb.state == "listening":
                orb.stop_recording.set()
        _was_down = is_down

        alt_down = bool(u.GetAsyncKeyState(0x12) & 0x8000)
        pal_combo = alt_down and bool(u.GetAsyncKeyState(0x20) & 0x8000)
        if pal_combo and not _was_pal:
            studio.palette_popup.toggle_open()
        lsr_down = alt_down and bool(u.GetAsyncKeyState(0x4C) & 0x8000)
        if lsr_down and not getattr(orb, "_was_lsr", False):
            orb.signals.toggle_laser.emit()
        orb._was_lsr = lsr_down
        clip_down = alt_down and bool(u.GetAsyncKeyState(0x47) & 0x8000)
        if clip_down and not getattr(orb, "_was_clip_hk", False):
            def _hk_clip():
                orb.signals.show_note.emit("Clipping last 30s...")
                out_p, msg = orb.replay_mgr.save_clip(30)
                if out_p:
                    play_clicky_sfx("done", orb)
                    unlock_trophy("clip_lord", orb)
                    orb._gui_bridge.req_clip_toast.emit(os.path.basename(out_p))
                orb.signals.show_note.emit(msg)
            threading.Thread(target=_hk_clip, daemon=True).start()
        orb._was_clip_hk = clip_down
        xh_down = alt_down and bool(u.GetAsyncKeyState(0x58) & 0x8000)
        if xh_down and not getattr(orb, "_was_xh", False):
            orb.crosshair_enabled = not getattr(orb, "crosshair_enabled", False)
            orb._gui_bridge.req_crosshair.emit()
            save_v30_state(orb, orb.palette, orb.width())
        orb._was_xh = xh_down
        cv_down = alt_down and bool(u.GetAsyncKeyState(0x56) & 0x8000)
        if cv_down and not getattr(orb, "_was_cv", False):
            orb._gui_bridge.req_clip_vault.emit()
        orb._was_cv = cv_down
        _was_pal = pal_combo

    def _check_task_nudges():
        now = time.time()
        items = load_tasks()
        changed = False
        for t in items:
            if not t.get("done") and not t.get("notified") and t.get("due_ts") and now >= float(t["due_ts"]):
                t["notified"] = True
                changed = True
                msg = f"Hype Nudge: Time to {t['title']}!"
                orb.signals.show_note.emit(msg)
                if orb.mod_flags.get("Neural TTS Replies", True):
                    speak_text(msg, getattr(orb, "voice_pref", "Kid (Ana Neural)"), getattr(orb, "voice_rate", 2))
        if changed:
            save_tasks(items)

    _nudge_timer = QTimer()
    _nudge_timer.timeout.connect(_check_task_nudges)
    _nudge_timer.start(10000)

    orb.signals.wake_trigger.connect(lambda: orb.start_listening(from_wake=True))
    _start_wake_word_daemon(orb)

    _hk_timer = QTimer()
    _hk_timer.timeout.connect(_poll_hotkey)
    _hk_timer.start(15)

    def _on_clip_change():
        txt = QApplication.clipboard().text().strip()
        if txt and len(txt) <= 2500:
            hist = orb.clip_history
            if txt in hist:
                hist.remove(txt)
            hist.insert(0, txt)
            if len(hist) > 20:
                hist.pop()
    QApplication.clipboard().dataChanged.connect(_on_clip_change)

    def _orb_timer_tick():
        if getattr(orb, "timer_end", 0.0) > 0.0 and time.time() >= orb.timer_end:
            lbl = getattr(orb, "timer_label", "Timer")
            orb.timer_end = 0.0
            orb.timer_start = 0.0
            play_clicky_sfx("done", orb)
            msg = f"Timer complete! ({lbl})"
            orb.signals.show_note.emit(msg)
            if orb.mod_flags.get("Neural TTS Replies", True):
                speak_text("Time is up!", orb.voice_pref, orb.voice_rate)
    _sec_timer = QTimer()
    _sec_timer.timeout.connect(_orb_timer_tick)
    _sec_timer.start(1000)

    if not os.path.exists(GROQ_KEY_FILE):
        QTimer.singleShot(450, lambda: WelcomeWizardDialog(studio).exec())
    sys.exit(app.exec())
