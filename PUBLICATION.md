# H2PATH — public research archive and reader edition

## Start with the mathematical paper — reader edition, 5 December 2026

- **[English mathematical paper (PDF, 30 pages)](reader-edition/2026-12-05/H2PATH_Reader_Edition.pdf)** — a unified exposition of the model, assumptions, cited strong approximation, path comparison, reference limit, and final theorem.
- **[日本語読解・検証ガイド（PDF、6頁）](reader-edition/2026-12-05/H2PATH_Reading_Guide_JA.pdf)** — the physical question, proof strategy, and points to verify.
- [Editable LaTeX and reproduction instructions](reader-edition/2026-12-05/) · [Compact reading package (ZIP)](reader-edition/downloads/H2PATH_Human_Review_Package_2026-12-05.zip)

The reader edition can be read without Lean. It reorganizes the frozen research record for independent review; it does not change the original model, initial law, common clock, or the full scale range for every fixed α > 4. The one-site strong approximation A retains its cited paper proof and remains unformalized. The final Lean boundary is still `oneSiteSkeletonApprox → catDynamicLLNTarget`. No new Lean rebuild or external expert endorsement is claimed. The original archive and its version DOI below are preserved.

**Reader edition on Zenodo:** [DOI 10.5281/zenodo.24849389](https://doi.org/10.5281/zenodo.24849389) · [Record](https://zenodo.org/records/24849389). Published 5 December 2026, version `public-v2`, creator `xxxxx119` (no affiliation listed). This version archives the reader edition and the repository snapshot at [commit `8ad10e2`](https://github.com/xxxxx119/cat-map-heat-transport/commit/8ad10e201594e642a07028941e1bf3b321814c0d). Subsequent citation and navigation updates to the live branch are outside that snapshot.

**Citation for the reader edition:** xxxxx119 (2026). *A dynamic law of large numbers for heat transport under cat-map forcing* (public-v2) [Preprint]. Zenodo. https://doi.org/10.5281/zenodo.24849389

**Original version on Zenodo (public-v1):** [DOI 10.5281/zenodo.24657701](https://doi.org/10.5281/zenodo.24657701) · [Record](https://zenodo.org/records/24657701). Published 30 November 2026, version `public-v1`, creator `xxxxx119` (no affiliation listed). The DOI identifies the fixed 334-file snapshot at [commit `a924ed9`](https://github.com/xxxxx119/cat-map-heat-transport/commit/a924ed9954ca6bf5b7c39ac56dbe6a90a47842c6), not subsequent changes to the live branch. Independent expert review and priority assessment remain pending.

**Citation for the original version:** xxxxx119 (2026). *A dynamic law of large numbers for heat transport under cat-map forcing* (public-v1) [Preprint]. Zenodo. https://doi.org/10.5281/zenodo.24657701

The public-v1 DOI archives the original snapshot. The root `PUBLICATION_MANIFEST.json` and `SHA256SUMS.txt` describe that original publication; the reader edition has its own [manifest](reader-edition/2026-12-05/MANIFEST.json).

**Preliminary research record, independent expert review and priority assessment pending.** This edition is based on the frozen 26 November 2026 H2PATH proof and the v3 expert-review submission. It does not assert peer-reviewed correctness, unconditional Lean formalization of the cat theorem, or world-first priority.

## Read the research

- [Three-page English summary (PDF)](summary/English_Summary_revised.pdf) · [Markdown](summary/English_Summary_revised.md)
- [Integrated mathematical manuscript (Japanese)](research/PROOF.md) · [Definitions and initial data](research/DEFINITIONS.md)
- [Cat-specific strong approximation A](research/manuscripts/H2PATH_PC_AUDIT_1_proof.md) · [Citation conditions](research/A_CITATION_AUDIT.md) · [Zaitsev crosswalk](references/Zaitsev_Theorem_1_crosswalk.md)
- [Reference LLN argument](research/manuscripts/H2PATH_REF_DISS_1_proof_repaired.md) · [Mean response](research/manuscripts/MeanResponse.md) · [Nonuniform initial law](research/manuscripts/NonuniformInitial.md)
- [Prior art and scope of comparison](research/CLO_COMPARISON.md)
- [Formal verification scope](certification/FORMAL_SCOPE_EN.md) · [Verification status](PROOF_STATUS.md) · [Reproduction and dependencies](REPRODUCE.md)
- [Lean source](research/formal/src) · [Exact target](research/formal/src/H2Analysis/Model.lean) · [A](research/formal/src/H2Analysis/SkeletonCoupling.lean) · [Final declarations](research/formal/src/MeanResponse.lean) · [Audit module](research/formal/FinalAudit.lean)
- [AI disclosure](AI_DISCLOSURE.md) · [Third-party rights](RIGHTS.md) · [Provenance and checksums](PUBLICATION_MANIFEST.json) · [SHA256SUMS](SHA256SUMS.txt)

## Archive boundary

The public edition contains all 234 Lean files of v3-FIRST-SEND byte-for-byte, including its 218 integrated project modules (26 of those are pinned BrownianMotion dependencies). It also contains the historical source copies and pinned metadata required by the archived source-provenance table, the original runner scripts and selected final verification evidence. All 260 provenance rows are checked against the included files. The original mathematical claims, hypotheses, coupling, and proof terms are not altered. Publication-only link edits and the removal of an absolute private path from a verification log are recorded in the manifest.

The public edition omits private correspondence/review requests, internal AI and AVS audit records, old internal ZIPs, third-party paper PDFs, external dependency ZIPs and generated ProofWidgets assets, and the large raw proof export. The dependency pins and selected recorded outputs are included; the public edition by itself is **not** a standalone reproduction of every original run. No new Lean build or checker run is claimed.

Original v3-FIRST-SEND ZIP SHA-256: `15ef34292f1b01c6553cdfb0d555680e78ac3ccaf20b2147a98c3e38481f5603`. This identifies the frozen input, not the new public archive. The original public manifest identifies the original publication payload; the reader edition has its own manifest.
