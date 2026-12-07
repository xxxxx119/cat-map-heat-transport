# Editorial and verification scope

Date: 7 December 2026 — Reader edition 2, public-v3

Version DOI: https://doi.org/10.5281/zenodo.24942107

## Purpose

Present the H2PATH argument as an ordinary mathematical paper that can be assessed without reconstructing a chronology of audits or inspecting proof-assistant code. The Japanese companion explains the problem and the verification route.

## Changes in exposition

1. A single statement collects the microscopic model, initial law, common clock, scale, quantifiers, and limiting heat equation.
2. The proof strategy states the exact one-site coupling input and the complete N⁴ ε log⁴ comparison cost before the technical construction.
3. The finite-memory section explains conditional variance telescoping, both Gaussian couplings, measurable gluing, and return to the Haar marginal.
4. The reference section identifies the actual Wiener gauge process before applying its generator, and treats fixed-terminal variance separately from time oscillation.
5. The mean-response section follows the finite-offset Green-function argument and makes the order of limits explicit.
6. The final section derives the time maximum using a finite time grid and the modulus estimate, then passes from finitely many Fourier tests to the weak metric.
7. The appendices give a nonconstant admissible initial law, a falsification checklist, fixed-source links, and the exact formal boundary.

## Boundaries kept explicit

- The one-site strong approximation A remains an ordinary mathematical argument with cited inputs, not a completed Lean theorem.
- Published reader edition 1 and the frozen main proof use the CDKM/Young return-tower route. Reader edition 2 adopts the elementary reset construction already recorded in `research/manuscripts/AUDIT_A_STRONG_APPROXIMATION.md`, §2. Its common-space Borel realization and exponential error are explicit. CDKM and Young are not inputs to the adopted route; all frozen records retain their original text. The one-site coupling still uses Sakhanenko–Zaitsev, El Karoui–Tan measurable selection, and regular conditional distributions.
- The reference variance statement remains 6 K₄/N. The energy-coordinate calculation also explains the older stronger paper bound 4 K₄/N.
- The mean-response argument establishes the qualitative uniform limit needed by the final theorem; no sharper rate is claimed as a newly formalized result.
- Mean response is uniform over all shell states. Variance and oscillation are evaluated under the admissible slow law.
- The original common clock may depend on the fast and slow initial values. The phase-zero driver pair is independent of the slow initial state.
- This is a new document release. No external peer review, novelty certification, new Lean build, or extension of the formal boundary is asserted.

## Revision-specific checks

The finite-window lemma statement and the proof from §4.2 onward are preserved. The reset construction is checked directly, including the exact m-position event, its q^(2m) probability, the geometric tails, and the same Borel conditional-average function at all times. The resulting constants are C₀ = 8πβ + 4 and c₀ = log β. A separate downstream dependency review found no use of coding injectivity or towers after the finite-window lemma. This does not constitute an independent expert review of the complete theorem.

The accompanying reset-check script records exact finite algebra and exhaustive finite synchronization cases, together with source-preservation comparisons. Its finite checks supplement the general argument; they do not prove the full coupling or LLN. No new Lean build, public upload, or email send was performed.

## Earlier checks retained as dated evidence

The companion JSON files record the executed source-preservation, document, and finite algebra checks. The finite algebra checks concern exact polynomial identities at three finite sizes and two coefficient identities; their success does not verify the infinite sequence of models, strong coupling, or time-maximal convergence.

The new exposition was cross-read against the fixed research sources, and specific sign, notation, and reference issues found during editing were corrected. This is an AI-assisted editorial review, not a replacement for independent expert verification. The full mathematical reasoning is in the paper; a reviewer can disagree with or challenge any claimed bridge directly.

## Prepublication consistency pass — 7 December 2026

The reader date is `Reader edition 2 — working revision, 7 December 2026`, distinct from published reader edition 1 dated 5 December. Appendix B.1, B.2, and the bibliography distinguish the adopted reset proof from the historical CDKM/Young route. The Japanese guide and public-facing documentation make the same distinction. The old public-v2 DOI identifies the old edition only; the email drafts reserve a placeholder for a new version-specific DOI after publication. This pass changes presentation and provenance, not the mathematical sections or frozen research sources. No publication, email, new Lean build, or external expert review was performed.

## Release metadata pass — 7 December 2026

The final label is `Reader edition 2 — 7 December 2026`. Version public-v3 uses DOI https://doi.org/10.5281/zenodo.24942107. The preceding prepublication paragraph records the earlier working state; its placeholder and unpublished label are no longer the release metadata. Current citation and publication documents point to public-v3, and public-v2 remains the earlier CDKM/Young presentation. The root public-v1 manifest and checksums remain archived records rather than inventories of this release. No new Lean build or external peer review was performed.
