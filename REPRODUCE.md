# Reproduction guide — public edition

> **Frozen-version verification:** For the original public-v1 file manifest, use the [versioned Zenodo archive](https://doi.org/10.5281/zenodo.24657701) or [the exact 334-file GitHub commit](https://github.com/xxxxx119/cat-map-heat-transport/commit/a924ed9954ca6bf5b7c39ac56dbe6a90a47842c6), rather than a later live main checkout. The historical manifest and SHA-256 list remain unchanged. Later citation/navigation edits to `CITATION.cff`, `README_JP.md`, `PUBLICATION.md`, and `REPRODUCE.md` are outside that original snapshot. The original fixed proof and Lean files are unchanged.

This edition preserves the project sources and inherited verification evidence. The original complete source-build archive included external package ZIPs, generated ProofWidgets assets, a large raw checker export, and internal run logs. They are not redistributed in this public edition. **An independent full rebuild requires acquiring the pinned dependencies and generated assets; it has not been run for this edition.**

## 1. Inspect and verify the public files

Use Python 3.11 or later in the public archive root (or the GitHub checkout). The following command validates every entry in `PUBLICATION_MANIFEST.json`; it does not check mathematical truth.

```python
from pathlib import Path
from hashlib import sha256
import json
root = Path.cwd()
m = json.loads((root / 'PUBLICATION_MANIFEST.json').read_text(encoding='utf8'))
for row in m['files']:
    b = (root / row['path']).read_bytes()
    assert len(b) == row['bytes'] and sha256(b).hexdigest() == row['sha256'], row['path']
print(len(m['files']), 'payload files verified')
```

## 2. Inspect the formal theorem boundary

Read [the audit module](research/formal/FinalAudit.lean), [original target](research/formal/src/H2Analysis/Model.lean), [A](research/formal/src/H2Analysis/SkeletonCoupling.lean) and [final declarations](research/formal/src/MeanResponse.lean). The archived type output is [here](certification/evidence/final-type-axioms.txt). The cat theorem still takes A as an argument; the standard axioms alone do not establish that argument.

## 3. Acquire the original pinned build inputs

- Official [Lean 4.36.0 release](https://github.com/leanprover/lean4/releases/tag/v4.36.0), commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The original Windows x86-64 binaries are identified by [tool-binaries.json](research/formal/pinned/tool-binaries.json). The original Windows archive hashes are available at the official release.
- mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and eight other packages at the exact revisions in the [pinned package inventory](research/formal/pinned/packages/inventory.json). The 26 pinned BrownianMotion files at `8fd8dc52830cdd07cf9cc8eadd533e284425fa6f` are already included and licensed.
- The original `unpack_sources.py` expects nine archived packages and the archived ProofWidgets generated assets under `research/formal/pinned/packages/`. Obtain the exact archived inputs separately if reproducing the original byte-level build. If obtaining dependencies from git instead, check their exact revisions, normalized source hashes and required generated ProofWidgets inputs. Different archive layouts or builds require a new provenance record; they are not claimed equivalent in this release.

The unchanged runner checks source-provenance rows, revision pins, executable hashes on Windows and the pinned normalized upstream hashes. Once the original dependency inputs are available, the archived command sequence is:

```powershell
cd research/formal
python unpack_sources.py C:/h2repro/packages
python rebuild.py --mode full --bin C:/lean-4.36.0-windows/bin --packages C:/h2repro/packages --scratch C:/h2repro/full --logs C:/h2repro/logs
python check_after_build.py C:/h2repro/logs
```

These are example paths, not private machine paths. The package-unpacking step requires the omitted exact archives. A fresh scratch and logs directory separates any new run from the original recorded run. `--mode cached` has different prerequisites; do not label it as a full source rebuild. The [runner](research/formal/rebuild.py), [unpacker](research/formal/unpack_sources.py), [post-build checks](research/formal/check_after_build.py), [module inventory](research/formal/modules.json) and [source provenance](research/formal/source-provenance.json) are retained. `check_after_build.py` may additionally require omitted original archives for its archive-preservation checks.

## 4. Compare inherited verification records

See [formal scope](certification/FORMAL_SCOPE_EN.md), [result.json](certification/evidence/result.json), [export.json](certification/evidence/export.json), [export-records.json](certification/evidence/export-records.json), and [lean4lean output](certification/evidence/checker-lean4lean.txt). The full export was 523,399,452 bytes with SHA-256 `7bf79f83871e86068243fc9c0720afbefa7ae7e77c044ca25a7cb0fc81882289`. It is not included. The historical Windows run checked four terminal modules and the final export; no new run is implied by this guide.
