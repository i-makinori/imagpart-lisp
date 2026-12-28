@echo off
cd /d "%~dp0"
where py >nul 2>nul
if %errorlevel%==0 (
  start "" pyw -3 launcher.py
  exit /b
)
where pythonw >nul 2>nul
if %errorlevel%==0 (
  start "" pythonw launcher.py
  exit /b
)
echo Python 3 was not found. Install it from https://www.python.org/downloads/
echo Opening the browser app only.
start "" "public\index.html"
pause
