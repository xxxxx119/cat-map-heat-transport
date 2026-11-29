"""Reread the protected sources and reconstructed dependencies after a full build."""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
import os
from pathlib import Path
from zipfile import ZipFile


def read(p):
    return json.loads(p.read_text(encoding="utf8"))


def digest(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()


cli=argparse.ArgumentParser(description=__doc__)
cli.add_argument("logs",type=Path)
cli.add_argument("--original-archives",type=Path)
a=cli.parse_args()
root=Path(__file__).resolve().parent
logs=a.logs.resolve()
result=read(logs/"result.json")
if result["status"]!="complete" or result["mode"]!="full":
    raise ValueError("the full build must have completed")
closure=read(logs/"source-closure.json")["modules"]
state=read(logs/"rebuilt.json")
if set(closure)!=set(state):
    raise ValueError("source/build module coverage differs")
lib=Path(read(logs/"environment.json")["LEAN_PATH"].split(os.pathsep)[0])
object_count=0
for m,row in closure.items():
    if digest(Path(row["source"]))!=row["sha256"] or row["sha256"]!=state[m]["source"]:
        raise ValueError("source changed "+m)
    directory=(lib/Path(*m.split("."))).parent
    for filename,expected in state[m]["objects"].items():
        if digest(directory/filename)!=expected:
            raise ValueError("generated object changed "+str(directory/filename))
        object_count+=1
records=read(root/"source-provenance.json")
group=defaultdict(list)
for row in records:
    if digest(root/row["path"])!=row["sha256"]:
        raise ValueError("changed protected source "+row["path"])
    group[row["archive"]].append(row)
archives={}
if a.original_archives:
    for filename,entries in group.items():
        archive=a.original_archives/filename
        with ZipFile(archive) as z:
            original=Counter(x for x in z.namelist() if x.endswith(".lean"))
            if original!=Counter(row["member"] for row in entries):
                raise ValueError("archive Lean member set differs "+filename)
            for row in entries:
                if hashlib.sha256(z.read(row["member"])).hexdigest()!=row["sha256"]:
                    raise ValueError(row["member"])
        archives[filename]={"sha256":digest(archive),"lean_sources":len(entries)}
packages=root/"pinned/packages"
for name,item in read(packages/"inventory.json").items():
    if digest(packages/(name+".zip"))!=item.get("zip_sha256",item.get("sha256")):
        raise ValueError("changed dependency archive "+name)
export_info=read(logs/"export.json")
archive_info=read(logs/"export-archive.json")
archive_path=logs/archive_info["file"]
if archive_info["unpacked"]!=export_info or digest(archive_path)!=archive_info["sha256"]:
    raise ValueError("export archive metadata mismatch")
with ZipFile(archive_path) as z:
    if z.namelist()!=["final.ndjson"] or z.getinfo("final.ndjson").file_size!=export_info["bytes"]:
        raise ValueError("wrong export archive member")
    with z.open("final.ndjson") as member:
        unpacked_hash=hashlib.file_digest(member,"sha256").hexdigest()
if unpacked_hash!=export_info["sha256"] or unpacked_hash!=result["export_sha256"]:
    raise ValueError("distributed export differs from checked export")
output=dict(mode="full",source_modules_rechecked=len(closure),generated_objects_rechecked=object_count,packages=Counter(row["package"] for row in closure.values()),
    original_source_occurrences=len(records),distinct_original_contents=len({r["sha256"] for r in records}),
    archived_originals_compared=archives,dependencies_archives_checked=len(read(packages/"inventory.json")),
    compiled_audit_source_sha256=digest(root/"FinalAudit.lean"),formal_result_sha256=digest(logs/"result.json"),
    compressed_export_sha256=archive_info["sha256"],unpacked_export_sha256=unpacked_hash)
(logs/"after-build-source-identity.json").write_text(json.dumps(output,indent=1)+"\n",encoding="utf8")
print("post-build source identity verified",len(closure),len(records))
