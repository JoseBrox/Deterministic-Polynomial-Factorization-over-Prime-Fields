"""Replay the literal finite controls from this evidence bundle."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
TABLE = json.loads((ROOT / "data/expected-results.json").read_text())
for row in TABLE:
    path = (ROOT / row["path"]).resolve()
    if not path.is_relative_to(ROOT / "code"):
        raise ValueError(f"not an evidence path: {path}")
    if hashlib.sha256(path.read_bytes()).hexdigest() != row["sha256"]:
        raise ValueError(f"digest mismatch: {path}")
    if row["interpreter"] == "python3":
        command = [sys.executable, "-B"]
    elif row["interpreter"] == "node":
        command = ["node"]
    else:
        raise ValueError(f"unlisted interpreter: {path}")
    r = subprocess.run([*command, path.name], cwd=path.parent, text=True,
                       encoding="utf-8", capture_output=True, timeout=600, check=True)
    if r.stdout.strip() != row["stdout"].strip():
        raise ValueError(f"stdout mismatch: {path}")
    print(f"PASS {row['path']}")
print(f"{len(TABLE)} checked artifact hashes and exact stdout records.")
