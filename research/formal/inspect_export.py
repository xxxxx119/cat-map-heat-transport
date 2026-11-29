"""Read the named theorem and axiom records of a pinned Lean export."""
import hashlib
import json


def inspect_export(path, targets, allowed):
    prefixes = {""}
    for name in [*targets, *allowed]:
        parts = name.split(".")
        prefixes.update(".".join(parts[:i]) for i in range(1, len(parts)+1))
    names = {0: ""}
    theorems, axioms = {}, []
    digest = hashlib.sha256()
    metadata = None
    with path.open("rb") as lines:
        for number, line in enumerate(lines, 1):
            digest.update(line)
            if line.startswith(b'{"in":'):
                row = json.loads(line)
                part = row.get("str")
                if part and part["pre"] in names:
                    parent = names[part["pre"]]
                    name = (parent+"." if parent else "") + part["str"]
                    if name in prefixes:
                        names[row["in"]] = name
            elif line.startswith(b'{"thm":'):
                record = json.loads(line)["thm"]
                name = names.get(record["name"])
                if name in targets:
                    if name in theorems:
                        raise ValueError("duplicate theorem "+name)
                    theorems[name] = dict(line=number, **record)
            elif line.startswith(b'{"axiom":'):
                record = json.loads(line)["axiom"]
                name = names.get(record["name"])
                if name not in allowed:
                    raise ValueError(f"unpermitted export axiom at line {number}")
                axioms.append(name)
            elif line.startswith(b'{"meta":'):
                metadata = json.loads(line)["meta"]
    if set(theorems) != set(targets) or set(axioms) != set(allowed):
        raise ValueError("export theorem or axiom inventory mismatch")
    return dict(meta=metadata, sha256=digest.hexdigest(), target_records=theorems,axiom_records=axioms)
