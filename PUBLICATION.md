# H2PATH — public research archive and reader edition

## Reader edition 2 — 7 December 2026 (public-v3)

- **[English mathematical paper](reader-edition/2026-12-07/H2PATH_Reader_Edition.pdf)** — the edition with a direct reset proof of the finite-window lemma in §4.1.
- **[日本語読解・検証ガイド](reader-edition/2026-12-07/H2PATH_Reading_Guide_JA.pdf)**
- [Reader edition 2, editable LaTeX and reproduction instructions](reader-edition/2026-12-07/) · [Reader-edition history](reader-edition/README.md)

Reader edition 2 derives its §4.1 construction from [the frozen strong-approximation audit, §2](research/manuscripts/AUDIT_A_STRONG_APPROXIMATION.md). The frozen research presentation and published Reader edition 1 use the CDKM return/tower route. Reader edition 2 adopts the direct reset route, removing CDKM and Young from its finite-window proof. Sakhanenko's independent-sum theorem as stated by Zaitsev, El Karoui–Tan measurable selection, and regular conditional distributions remain in the one-site coupling argument.

The model, initial law, common clock, and full scale range for every fixed α > 4 are unchanged. A remains unformalized, and the final Lean boundary remains `oneSiteSkeletonApprox → catDynamicLLNTarget`. No new Lean rebuild or external expert endorsement is claimed. The primary citation and `CITATION.cff` identify Reader edition 2 (`public-v3`); the previous editions remain available below.

**Reader edition 2 on Zenodo:** [DOI 10.5281/zenodo.24942107](https://doi.org/10.5281/zenodo.24942107) · [Record](https://zenodo.org/records/24942107). Version `public-v3`, 7 December 2026, creator `xxxxx119` (no affiliation listed).

**Citation for Reader edition 2:** xxxxx119 (2026). *A dynamic law of large numbers for heat transport under cat-map forcing* (public-v3) [Preprint]. Zenodo. https://doi.org/10.5281/zenodo.24942107

## Previous Reader edition 1 — 5 December 2026 (public-v2)

- [English mathematical paper (PDF, 30 pages)](reader-edition/2026-12-05/H2PATH_Reader_Edition.pdf) · [日本語読解・検証ガイド（PDF、6頁）](reader-edition/2026-12-05/H2PATH_Reading_Guide_JA.pdf)
- [Published source and reproduction instructions](reader-edition/2026-12-05/) · [Published reading package (ZIP)](reader-edition/downloads/H2PATH_Human_Review_Package_2026-12-05.zip)

**Published Reader edition 1 on Zenodo:** [DOI 10.5281/zenodo.24849389](https://doi.org/10.5281/zenodo.24849389) · [Record](https://zenodo.org/records/24849389). Published 5 December 2026, version `public-v2`, creator `xxxxx119` (no affiliation listed). This previous edition uses the CDKM return/tower route and archives Reader edition 1 with the repository snapshot at [commit `8ad10e2`](https://github.com/xxxxx119/cat-map-heat-transport/commit/8ad10e201594e642a07028941e1bf3b321814c0d). It does not include Reader edition 2 or subsequent live-branch updates.

**Citation for published Reader edition 1:** xxxxx119 (2026). *A dynamic law of large numbers for heat transport under cat-map forcing* (public-v2) [Preprint]. Zenodo. https://doi.org/10.5281/zenodo.24849389

**Original version on Zenodo (public-v1):** [DOI 10.5281/zenodo.24657701](https://doi.org/10.5281/zenodo.24657701) · [Record](https://zenodo.org/records/24657701). Published 30 November 2026, version `public-v1`, creator `xxxxx119` (no affiliation listed). The DOI identifies the fixed 334-file snapshot at [commit `a924ed9`](https://github.com/xxxxx119/cat-map-heat-transport/commit/a924ed9954ca6bf5b7c39ac56dbe6a90a47842c6), not subsequent changes to the live branch. Independent expert review and priority assessment remain pending.

**Citation for the original version:** xxxxx119 (2026). *A dynamic law of large numbers for heat transport under cat-map forcing* (public-v1) [Preprint]. Zenodo. https://doi.org/10.5281/zenodo.24657701

**Verification scope:** The [public-v3 repository manifest](PUBLICATION_MANIFEST_public-v3.json) and [public-v3 checksums](SHA256SUMS_public-v3.txt) cover the fixed public-v3 repository ZIP, excluding those two inventory files themselves. Verify that ZIP, not a later live checkout: subsequent edits, including a commit annotation in `CITATION.cff`, are outside the snapshot. The root [PUBLICATION_MANIFEST.json](PUBLICATION_MANIFEST.json) and [SHA256SUMS.txt](SHA256SUMS.txt) remain **public-v1 records** and do not match the current repository tree; use them only with the original public-v1 archive or its exact pinned checkout. Reader edition 2 also has a separate [package manifest](reader-edition/2026-12-07/MANIFEST.json); see the [verification instructions](REPRODUCE.md). Published Reader edition 1 retains its [earlier manifest](reader-edition/2026-12-05/MANIFEST.json), while `CITATION.cff` now identifies Reader edition 2.

**Preliminary research record, independent expert review and priority assessment pending.** This edition is based on the frozen 26 November 2026 H2PATH proof and the v3 expert-review submission. It does not assert peer-reviewed correctness, unconditional Lean formalization of the cat theorem, or world-first priority.

## Read the summaries and frozen research record

- [Three-page English summary (PDF)](summary/English_Summary_revised.pdf) · [Markdown](summary/English_Summary_revised.md)
- [Integrated mathematical manuscript (Japanese)](research/PROOF.md) · [Definitions and initial data](research/DEFINITIONS.md)
- [Cat-specific strong approximation A](research/manuscripts/H2PATH_PC_AUDIT_1_proof.md) · [Historical return/tower citation conditions](research/A_CITATION_AUDIT.md) · [Zaitsev crosswalk](references/Zaitsev_Theorem_1_crosswalk.md)
- [Reference LLN argument](research/manuscripts/H2PATH_REF_DISS_1_proof_repaired.md) · [Mean response](research/manuscripts/MeanResponse.md) · [Nonuniform initial law](research/manuscripts/NonuniformInitial.md)
- [Prior art and scope of comparison](research/CLO_COMPARISON.md)
- [Formal verification scope](certification/FORMAL_SCOPE_EN.md) · [Verification status](PROOF_STATUS.md) · [Reproduction and dependencies](REPRODUCE.md)
- [Lean source](research/formal/src) · [Exact target](research/formal/src/H2Analysis/Model.lean) · [A](research/formal/src/H2Analysis/SkeletonCoupling.lean) · [Final declarations](research/formal/src/MeanResponse.lean) · [Audit module](research/formal/FinalAudit.lean)
- [AI disclosure](AI_DISCLOSURE.md) · [Third-party rights](RIGHTS.md) · [Archived public-v1 provenance](PUBLICATION_MANIFEST.json) · [Archived public-v1 checksums](SHA256SUMS.txt)

## Archive boundary

The original public edition contains all 234 Lean files of v3-FIRST-SEND byte-for-byte, including its 218 integrated project modules (26 of those are pinned BrownianMotion dependencies). It also contains the historical source copies and pinned metadata required by the archived source-provenance table, the original runner scripts and selected final verification evidence. All 260 provenance rows are checked against the included files. The original mathematical claims, hypotheses, coupling, and proof terms are not altered. Publication-only link edits and the removal of an absolute private path from a verification log are recorded in the manifest.

The public edition omits private correspondence/review requests, internal AI and AVS audit records, old internal ZIPs, third-party paper PDFs, external dependency ZIPs and generated ProofWidgets assets, and the large raw proof export. The dependency pins and selected recorded outputs are included; the public edition by itself is **not** a standalone reproduction of every original run. No new Lean build or checker run is claimed.

Original v3-FIRST-SEND ZIP SHA-256: `15ef34292f1b01c6553cdfb0d555680e78ac3ccaf20b2147a98c3e38481f5603`. This identifies the frozen input, not the new public archive. The original public manifest identifies the public-v1 payload. Each dated reader-edition package has its own manifest.
