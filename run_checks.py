"""Replay every required check with Python 3.10+ and the standard library."""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
checks = [
    ("Minimal ring length; exact path certificates", ["minimality.py"]),
    ("Parametric Fourier algebra", ["necklace_certificate.py"]),
    ("Parametric residual identity", ["verify_residual_identity.py"]),
    ("Metamath ring implication", ["verify_mm.py", "axis.mm"]),
    ("All integer inputs for fixed widths up to circumference 30", ["width_audit.py"]),
    ("Direct finite search, independent of the classification proof", ["necklace_audit.py"]),
]
for title, arguments in checks:
    print(f"\n=== {title} ===", flush=True)
    subprocess.run([sys.executable, *arguments], cwd=ROOT, check=True)
print("\nAll checks completed.", flush=True)
