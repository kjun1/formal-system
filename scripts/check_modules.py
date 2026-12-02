#!/usr/bin/env python3
"""Check that every library source is explicitly imported by the root."""
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
module_files = sorted((root / "FormalSystem").rglob("*.lean"))
expected = {".".join(p.relative_to(root).with_suffix("").parts) for p in module_files}
root_text = (root / "FormalSystem.lean").read_text(encoding="utf-8")
imports = set(re.findall(r"^import\s+(FormalSystem\.[\w.]+)\s*$", root_text, re.M))
missing, stale = expected - imports, imports - expected
if not expected or missing or stale:
    raise SystemExit(f"Root import coverage failed: missing={sorted(missing)}, stale={sorted(stale)}")
print(f"Root import coverage: {len(expected)} modules")
