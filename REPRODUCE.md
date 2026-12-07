# Reproduction guide — versioned editions and frozen research

> **Verification scope:** The root `PUBLICATION_MANIFEST.json` and `SHA256SUMS.txt` are preserved **public-v1 records**, not checksums for the current repository tree. Current citation, navigation, proof-status and summary files differ from the original entries. Run those historical checks only against the [original public-v1 Zenodo archive](https://doi.org/10.5281/zenodo.24657701) or [the exact pinned GitHub commit](https://github.com/xxxxx119/cat-map-heat-transport/commit/a924ed9954ca6bf5b7c39ac56dbe6a90a47842c6). A mismatch against the current checkout is therefore expected. The fixed research and Lean files remain unchanged.

This edition preserves the project sources and inherited verification evidence. The original complete source-build archive included external package ZIPs, generated ProofWidgets assets, a large raw checker export, and internal run logs. They are not redistributed in this public edition. **An independent full rebuild requires acquiring the pinned dependencies and generated assets; it has not been run for this edition.**

## 1. Verify the intended edition

### Fixed public-v3 repository ZIP

Use the fixed repository ZIP for [public-v3, 7 December 2026](https://doi.org/10.5281/zenodo.24942107). The release-wide [PUBLICATION_MANIFEST_public-v3.json](PUBLICATION_MANIFEST_public-v3.json) and [SHA256SUMS_public-v3.txt](SHA256SUMS_public-v3.txt) cover its complete payload except those two inventory files themselves. Inside the extracted fixed ZIP, run:

```bash
sha256sum -c SHA256SUMS_public-v3.txt
```

These records identify the release snapshot, not later live-branch contents. Subsequent changes, including a commit annotation added to `CITATION.cff`, can make a live checkout differ from these hashes. Keep the release inventory unchanged and verify the fixed ZIP.

### Reader edition 2 package — public-v3, 7 December 2026

The current reader edition is [DOI 10.5281/zenodo.24942107](https://doi.org/10.5281/zenodo.24942107). Its [package manifest](reader-edition/2026-12-07/MANIFEST.json) records the dated reader package, and its [reproduction guide](reader-edition/2026-12-07/REPRODUCE.md) covers the PDFs and supplied checks. From the repository root, verify that package with:

```bash
python reader-edition/2026-12-07/verify_manifest.py
```

This verifies the reader package's file identity, not the complete repository or mathematical validity. The previous [Reader edition 1 manifest](reader-edition/2026-12-05/MANIFEST.json) remains specific to that earlier `public-v2` package.

### Original public-v1 archive or exact pinned checkout

Use Python 3.11 or later **inside the original public-v1 archive root or the exact pinned checkout linked above**. The following command validates its `PUBLICATION_MANIFEST.json`; it is not a current-release check and does not check mathematical truth. The same original-snapshot restriction applies to `sha256sum -c SHA256SUMS.txt`.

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
