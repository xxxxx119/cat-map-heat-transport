"""Materialize the archived third-party sources in an empty directory."""
import hashlib
import json
from pathlib import Path
import sys
from zipfile import ZipFile

archive_dir=Path(__file__).resolve().parent/"pinned/packages"
dest=Path(sys.argv[1]).resolve()
if dest.exists() and any(dest.iterdir()):
    raise SystemExit("Select an empty destination.")
dest.mkdir(parents=True,exist_ok=True)
inventory=json.loads((archive_dir/"inventory.json").read_text())
for name,rec in inventory.items():
    archive=archive_dir/(name+".zip")
    sha=rec.get("zip_sha256",rec.get("sha256"))
    with archive.open("rb") as f:
        if hashlib.file_digest(f,"sha256").hexdigest()!=sha:
            raise ValueError(archive)
    out=dest/("proofwidgets" if name=="proofwidgets-generated-assets" else name)
    with ZipFile(archive) as z:
        for member in z.infolist():
            if not (out/member.filename).resolve().is_relative_to(out):
                raise ValueError(member.filename)
        z.extractall(out)
    if "revision" in rec:
        (out/".h2path-release-revision").write_text(rec["revision"]+"\n",encoding="ascii")
print(dest)
