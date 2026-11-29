"""Serial, resumable source builds and checks. See REPRODUCE.md."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from zipfile import ZipFile, ZIP_DEFLATED
from inspect_export import inspect_export

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "src"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--bin", type=Path, required=True)
parser.add_argument("--packages", type=Path, required=True)
parser.add_argument("--scratch", type=Path, required=True)
parser.add_argument("--logs", type=Path, required=True)
parser.add_argument("--mode", choices=["inventory","cached","full"], required=True)
parser.add_argument("--checked-export-logs",type=Path,
    help="Reuse four previous exit records only if the newly exported bytes, tool hashes and targets agree.")
a = parser.parse_args()
bin_dir, packages, scratch, logs = (p.resolve() for p in (a.bin,a.packages,a.scratch,a.logs))
logs.mkdir(parents=True,exist_ok=True)
scratch.mkdir(parents=True,exist_ok=True)
def save(p, data):
    tmp = p.with_suffix(p.suffix + ".tmp")
    tmp.write_text(json.dumps(data, ensure_ascii=False, indent=1)+"\n",encoding="utf8")
    tmp.replace(p)

def sha(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()

def tool(name):
    return bin_dir/(name+(".exe" if os.name=="nt" else ""))

by_mod = json.loads((ROOT/"modules.json").read_text(encoding="utf8"))
for row in json.loads((ROOT/"source-provenance.json").read_text(encoding="utf8")):
    if sha(ROOT/row["path"]) != row["sha256"]:
        raise ValueError("modified original source "+row["path"])
lock = json.loads((ROOT/"pinned/lean-analysis/lake-manifest.json").read_text(encoding="utf8"))
roots = {}
pins = {}
for pkg in lock["packages"]:
    if pkg["type"]=="git":
        name = pkg["name"]
        root = packages/name
        if (root/".git").exists():
            got = subprocess.check_output(["git","-C",root,"rev-parse","HEAD"],text=True).strip()
        else:
            got = (root/".h2path-release-revision").read_text(encoding="ascii").strip()
        if got != pkg["rev"]:
            raise ValueError((name,got,pkg["rev"]))
        roots[name] = root
        pins[name] = got
save(logs/"pins.json",pins)
exe_pins = json.loads((ROOT/"pinned/tool-binaries.json").read_text(encoding="utf8"))
for row in exe_pins:
    if os.name=="nt" and sha(bin_dir/row["name"]) != row["sha256"]:
        raise ValueError("wrong binary "+row["name"])
version = subprocess.check_output([tool("lean"),"--version"],text=True).strip()
if "4.36.0" not in version or "611c117b" not in version:
    raise ValueError(version)
env = dict(os.environ,LEAN_NUM_THREADS="1",PATH=str(bin_dir)+os.pathsep+os.environ["PATH"])
lib = scratch/"lib"
lib.mkdir(exist_ok=True)
core = bin_dir.parent/"lib/lean"
env["LEAN_PATH"] = os.pathsep.join(map(str,[lib,*(r/".lake/build/lib/lean" for r in roots.values() if a.mode=="cached"),core]))
save(logs/"environment.json",dict(lean=version,LEAN_PATH=env["LEAN_PATH"],mode=a.mode,bin=str(bin_dir),num_threads=1))
imports_re = re.compile(r"^\s*(?:public\s+|meta\s+|private\s+)*import\s+(?:all\s+)?([\w.«»'-]+)",re.M)
def imports(file):
    text=file.read_text(encoding="utf-8-sig")
    # Scan only the command header, allowing nested block comments and line comments.
    text=re.sub(r"--[^\n]*","",text) if "/-" not in text else text
    i=depth=0
    for line in text.splitlines():
        line2=[]
        i=0
        while i<len(line):
            pair=line[i:i+2]
            if pair=="/-":
                depth+=1
                i+=2
            elif depth and pair=="-/":
                depth-=1
                i+=2
            elif not depth and pair=="--":
                break
            else:
                if not depth:
                    line2.append(line[i])
                i+=1
        cmd="".join(line2).strip()
        if not cmd or cmd in {"prelude","module"}:
            continue
        m=imports_re.fullmatch(cmd)
        if m:
            yield m[1]
        else:
            if "import " in cmd and not cmd.startswith(("set_option","open","namespace")):
                raise RuntimeError(f"unparsed import in {file}: {cmd}")
            break

order, data, busy, core_used = [], {}, set(), set()
def visit(mod):
    if mod in data or mod in core_used:
        return
    if mod in busy:
        raise ValueError("import cycle "+mod)
    rel=Path(*(s.strip("«»") for s in mod.split("."))).with_suffix(".lean")
    if mod in by_mod:
        pkg, root, p = "H2PATH", SRC, SRC/by_mod[mod]
    elif (core/rel.with_suffix(".olean")).is_file():
        core_used.add(mod)
        return
    else:
        matches=[(k,r,r/rel) for k,r in roots.items() if (r/rel).is_file()]
        if len(matches)!=1:
            raise ValueError((mod,matches))
        pkg,root,p=matches[0]
    busy.add(mod)
    deps=list(imports(p))
    for d in deps:
        visit(d)
    busy.remove(mod)
    data[mod]=dict(package=pkg,source=str(p),root=str(root),sha256=sha(p),imports=deps)
    order.append(mod)
for m in [*sorted(by_mod)]:
    visit(m)
expected_src=ROOT/"pinned/upstream-normalized-sha256.json"
if expected_src.is_file():
    expected=json.loads(expected_src.read_text(encoding="utf8"))
    seen={m:hashlib.sha256(Path(row["source"]).read_bytes().replace(b"\r\n",b"\n")).hexdigest()
          for m,row in data.items() if row["package"]!="H2PATH"}
    if seen!=expected:
        raise ValueError("upstream source closure differs from fixed revision")
save(logs/"source-closure.json",dict(packages=Counter(v["package"] for v in data.values()),order=order,modules=data,core_direct=sorted(core_used)))
print(len(order),"non-toolchain source modules",dict(Counter(v["package"] for v in data.values())),flush=True)
if a.mode=="inventory":
    sys.exit()
def run(label,argv,stdout=None):
    cwd=scratch
    tic=time.monotonic()
    with (stdout or logs/(label+".txt")).open("wb") as out, (logs/(label+".stderr.txt")).open("wb") as err:
        rc=subprocess.run(list(map(str,argv)),cwd=cwd,env=env,stdout=out,stderr=err).returncode
    with (logs/"commands.jsonl").open("a",encoding="utf8") as f:
        f.write(json.dumps(dict(label=label,argv=list(map(str,argv)),cwd=str(cwd),exit=rc,seconds=round(time.monotonic()-tic,3)))+"\n")
    if rc:
        raise RuntimeError(f"{label} exit {rc} (see stdout and stderr)")
state_file=scratch/"completed.json"
identity_file=scratch/"build-identity.json"
mathlib_options=["-DautoImplicit=false","-DmaxSynthPendingDepth=3","-Dpp.unicode.fun=true"]
identity=dict(mode=a.mode,version=version,packages=pins,tool_sha256=sha(tool("lean")),
    source_closure=hashlib.sha256(json.dumps({m:(v["sha256"],v["imports"]) for m,v in data.items()},sort_keys=True).encode()).hexdigest(),
    mathlib_options=mathlib_options,LEAN_PATH=env["LEAN_PATH"],checkout=str(packages),local_root=str(SRC),recipe=1)
if identity_file.exists():
    if json.loads(identity_file.read_text(encoding="utf8")) != identity:
        raise ValueError("different build identity, choose a fresh scratch directory")
elif state_file.exists() or any(lib.iterdir()):
    raise ValueError("unidentified pre-existing build, choose a fresh scratch directory")
else:
    save(identity_file,identity)
checkpoint=scratch/"completed"
checkpoint.mkdir(exist_ok=True)
state={}
def objects(out):
    return {p.name:sha(p) for p in sorted(out.parent.glob(out.stem+".*"))
            if p.is_file() and p.name[len(out.stem):] in {".olean",".olean.private",".olean.server",".ir",".ir.sig"}}
for m in order:
    row=data[m]
    if a.mode=="cached" and row["package"]!="H2PATH":
        continue
    out=(lib/Path(*m.split("."))).with_suffix(".olean")
    mark=checkpoint/(m+".json")
    if mark.is_file() and out.is_file():
        rec=json.loads(mark.read_text(encoding="utf8"))
        if rec["source"]==row["sha256"] and rec["objects"]==objects(out):
            state[m]=rec
            continue
    out.parent.mkdir(parents=True,exist_ok=True)
    opts=mathlib_options if row["package"]=="mathlib" else []
    run("build-"+m,[tool("lean"),"-j1",*opts,"-R",row["root"],"-o",out,row["source"]])
    state[m]={"source":row["sha256"],"objects":objects(out)}
    if out.name not in state[m]["objects"]:
        raise RuntimeError("missing output "+str(out))
    save(mark,state[m])
    if len(state)%20==0:
        print(len(state),m,flush=True)
save(state_file,state)
save(logs/"rebuilt.json",state)
run("final-type-axioms",[tool("lean"),"-j1","-R",ROOT,ROOT/"FinalAudit.lean"])
text=(logs/"final-type-axioms.txt").read_text(encoding="utf8")
ns="H2Path.Model.ResearchQuestion."
targets=[ns+m for m in ["referenceHydroTheorem_proved","originalSupply_of_skeleton","cat_lln_of_skeleton","nonuniform_legalInitial_exists"]]
allowed={"propext","Classical.choice","Quot.sound"}
for name in targets:
    found=re.search("'"+re.escape(name)+r"' depends on axioms: \[([^\]]+)\]",text)
    if not found or set(re.findall(r"[\w.]+",found[1])) != allowed:
        raise ValueError("unexpected axioms: "+name)
for m in ("MeanResponse","NonuniformInitial","CitationScope","ZaitsevMomentExample"):
    run("kernel-replay-"+m,[tool("leanchecker"),"--verbose",m])
out=lib/"FinalAudit.olean"
run("build-FinalAudit",[tool("lean"),"-j1","-R",ROOT,"-o",out,ROOT/"FinalAudit.lean"])
export=scratch/"final.ndjson"
run("export",[tool("leanexport"),"FinalAudit","--",*targets],stdout=export)
inventory=inspect_export(export,targets,allowed)
save(logs/"export-records.json",inventory)
export_id=dict(targets=targets,bytes=export.stat().st_size,sha256=inventory["sha256"])
save(logs/"export.json",export_id)
if a.mode=="full":
    archive=logs/"terminal-export.zip"
    with ZipFile(archive.with_suffix(".tmp"),"w",compression=ZIP_DEFLATED,compresslevel=3) as z:
        z.write(export,"final.ndjson")
    archive.with_suffix(".tmp").replace(archive)
    save(logs/"export-archive.json",dict(file=archive.name,sha256=sha(archive),member="final.ndjson",unpacked=export_id))
previous=a.checked_export_logs
if previous is not None and (previous/"result.json").exists():
    result=json.loads((previous/"result.json").read_text(encoding="utf8"))
    old_env=json.loads((previous/"environment.json").read_text(encoding="utf8"))
    previous_export=json.loads((previous/"export.json").read_text(encoding="utf8"))
    checker_names={"checker-default","checker-paranoid","checker-lean4lean","checker-nanoda"}
    executed={row["label"] for line in (previous/"commands.jsonl").read_text(encoding="utf8").splitlines()
              if (row:=json.loads(line))["exit"]==0}
    if (previous_export==export_id and result["status"]=="complete" and result["targets"]==targets
          and result["export_sha256"]==export_id["sha256"]
          and checker_names <= executed and (Path(old_env["bin"]).resolve()==bin_dir)
          and os.name=="nt"):
        save(logs/"result.json",dict(status="complete",mode=a.mode,axioms=sorted(allowed),targets=targets,
             source_modules=len(state),export_sha256=export_id["sha256"],external_acceptance_from_identical_bytes=str(previous.resolve())))
        sys.exit()
nanoda=scratch/"nanoda.json"
save(nanoda,dict(use_stdin=False,export_file_path=str(export),permitted_axioms=sorted(allowed),
    unpermitted_axiom_hard_error=True,num_threads=1,nat_extension=True,string_extension=True))
for label,args in [("default",[tool("leanchecker"),"--from-export",export]),
        ("paranoid",[tool("leanchecker-paranoid"),"--from-export",export]),
        ("lean4lean",[tool("lean4lean"),"--import",export]),("nanoda",[tool("nanoda_bin"),nanoda])]:
    run("checker-"+label,args)
save(logs/"result.json",dict(status="complete",mode=a.mode,axioms=sorted(allowed),targets=targets,
    source_modules=len(state),export_sha256=sha(export)))
