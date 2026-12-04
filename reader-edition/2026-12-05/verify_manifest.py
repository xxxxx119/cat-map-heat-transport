#!/usr/bin/env python3
"""Verify package identity only; this does not verify mathematical truth."""
from pathlib import Path
import hashlib
import json
import sys

root = Path(__file__).resolve().parent
manifest = json.loads((root / "MANIFEST.json").read_text(encoding="utf-8"))
failures = []
for item in manifest["files"]:
    path = root / item["path"]
    if not path.is_file():
        failures.append({"path": item["path"], "reason": "missing"})
        continue
    data = path.read_bytes()
    if len(data) != item["bytes"] or hashlib.sha256(data).hexdigest() != item["sha256"]:
        failures.append({"path": item["path"], "reason": "size or hash differs"})
print(json.dumps({"scope": "file identity only", "files_checked": len(manifest["files"]),
                  "failures": failures}, ensure_ascii=False, indent=2))
sys.exit(1 if failures else 0)
