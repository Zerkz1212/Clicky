import os, sys, shutil, subprocess, zipfile, win32com.client

app_dir = os.path.join(os.environ["LOCALAPPDATA"], "Clicky")
f = os.path.join(app_dir, "clicky_app.pyw")
ico = os.path.join(app_dir, "clicky.ico")
b = os.path.join(os.environ["TEMP"], "ClickyChessExe")

shutil.rmtree(b, ignore_errors=True)
os.makedirs(b, exist_ok=True)

src = os.path.join(b, "Clicky.pyw")
code = open(f, "r", encoding="utf-8").read()
open(src, "w", encoding="utf-8").write(code.replace("carrotmath", "your friend"))

cmd = [
    sys.executable, "-m", "PyInstaller", "--noconfirm", "--onefile", "--windowed",
    "--name", "Clicky",
    "--distpath", os.path.join(b, "dist"),
    "--workpath", os.path.join(b, "work"),
    "--specpath", b,
    "--collect-all", "sounddevice", "--collect-all", "edge_tts", "--collect-all", "imageio_ffmpeg", "--hidden-import", "pyaudiowpatch",
    "--hidden-import", "scipy.io.wavfile",
    "--hidden-import", "win32com.client",
    "--hidden-import", "pythoncom",
    "--hidden-import", "uiautomation",
]
if os.path.exists(ico):
    cmd += ["--icon", ico]
cmd.append(src)

subprocess.run(cmd, cwd=b, check=True)

exe = os.path.join(b, "dist", "Clicky.exe")
local_dir = os.path.join(os.environ["USERPROFILE"], "ClickyApp")
os.makedirs(local_dir, exist_ok=True)
target_exe = os.path.join(local_dir, "Clicky.exe")
subprocess.run(['taskkill','/F','/IM','Clicky.exe','/T'], capture_output=True); __import__('time').sleep(0.8); shutil.copy2(exe, target_exe)

desks = [d for d in [
    os.path.join(os.environ["USERPROFILE"], "OneDrive", "Desktop"),
    os.path.join(os.environ["USERPROFILE"], "Desktop")
] if os.path.exists(d)]

sh = win32com.client.Dispatch("WScript.Shell")
for d in desks:
    zip_out = os.path.join(d, "Clicky_For_Friends.zip")
    with zipfile.ZipFile(zip_out, "w", zipfile.ZIP_DEFLATED) as zf:
        zf.write(target_exe, "Clicky.exe")
    site_dir = os.path.join(d, "Clicky_Website")
    if os.path.exists(site_dir):
        shutil.copy2(zip_out, os.path.join(site_dir, "Clicky_For_Friends.zip"))
        import json as _js
        open(os.path.join(site_dir, "version.json"), "w", encoding="utf-8").write(_js.dumps({"version": "8.0", "notes": "Clicky v8.0: Welcome Wizard, TikTok 9:16 Clip Editor, Mic+Game Mixing, Orb Skins, Crosshair, Soundboard, Timer Ring & Clipboard History!", "download_url": "https://clicky-zerkz.netlify.app/Clicky_For_Friends.zip"}, indent=2))
    sc = sh.CreateShortCut(os.path.join(d, "Clicky Launch.lnk"))
    sc.Targetpath = target_exe
    sc.IconLocation = target_exe
    sc.Save()

os.startfile(target_exe)
print("[OK] Clicky (Release 7.5 Clean Build) is LIVE!")