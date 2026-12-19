#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

pin=$(<lean-toolchain)
expected=${pin##*:v}
actual=$(lake env lean --version)
if [[ "$actual" != "Lean (version $expected,"* ]]; then
  printf 'Expected %s, got %s\n' "$pin" "$actual" >&2
  exit 1
fi

lake build
audit=$(mktemp)
trap 'rm -f "$audit"' EXIT
lake env lean -t0 -DwarningAsError=true Audit.lean | tee "$audit"
python3 - "$audit" <<'PY'
import re
import sys
from pathlib import Path

allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = re.findall(r"^#print axioms ([\w.]+)$", Path("Audit.lean").read_text(), re.M)
reports = {}
output = re.sub(r"\n[ \t]+", " ", Path(sys.argv[1]).read_text())
for line in output.splitlines():
    match = re.fullmatch(r"'([\w.]+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
    if not match:
        raise SystemExit(f"Unrecognized axiom audit output: {line}")
    name, body = match.groups()
    if name in reports:
        raise SystemExit(f"Duplicate audit report: {name}")
    reports[name] = {ax.strip() for ax in (body or "").split(",") if ax.strip()}
if not expected or set(reports) != set(expected):
    raise SystemExit("Missing or unexpected axiom reports")
for name, axioms in reports.items():
    if extra := axioms - allowed:
        raise SystemExit(f"{name}: disallowed axioms {sorted(extra)}")
print(f"Axiom allowlist passed for {len(reports)} theorems.")
PY
