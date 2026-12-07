# Proof status

[Reader edition 2](reader-edition/2026-12-07/), dated **7 December 2026**, is version `public-v3`: [DOI 10.5281/zenodo.24942107](https://doi.org/10.5281/zenodo.24942107). The earlier [public-v2 DOI](https://doi.org/10.5281/zenodo.24849389) identifies Reader edition 1 (5 December 2026), whose finite-window proof uses the CDKM return/tower route.

| Item | Status |
|---|---|
| Specified cat-map dynamic LLN for every fixed alpha > 4 | Frozen citation-based mathematical proof manuscript; independent expert review pending |
| A (`oneSiteSkeletonApprox`) in the frozen research and published Reader edition 1 | Model-specific paper construction using the CDKM return/tower route for finite windows; Lean proof term outstanding |
| Finite-window component of A in Reader edition 2, §4.1 | Direct reset proof of the same finite-window lemma, derived from [the frozen strong-approximation audit, §2](research/manuscripts/AUDIT_A_STRONG_APPROXIMATION.md); no CDKM or Young input to this finite-window proof; A remains unformalized |
| `referenceHydroTheorem_proved` | Checked Lean proof of the actual Wiener reference mean response, variance and time oscillation |
| `originalSupply_of_skeleton` | Checked implication from A to `OriginalSupply` |
| `cat_lln_of_skeleton` | Checked implication from A to `catDynamicLLNTarget`; **FORMAL_CONDITIONAL** |
| Nonuniform initial law | Checked existence theorem using one law sequence for all positive pinning parameters |
| Priority, generalization and peer review | Not established |

The one-site argument still uses Sakhanenko's independent-sum theorem as stated by Zaitsev, El Karoui–Tan measurable selection, and regular conditional distributions. The paper-proof revision leaves the frozen formal boundary `oneSiteSkeletonApprox → catDynamicLLNTarget` unchanged; it supplies no Lean proof term for A.

The inherited full build compiled 3,588 modules (3,370 external and 218 project, including 26 pinned BrownianMotion modules), replayed four terminal modules and checked one export using four checker modes (default Lean and paranoid share a kernel implementation; lean4lean and nanoda are other implementations). The four named declarations' transitive axioms were the standard three. This does not discharge A. The original public edition's preparation checked file preservation and digests, not the mathematical proof afresh. See [formal scope](certification/FORMAL_SCOPE_EN.md), [type/axiom output with private path removed](certification/evidence/final-type-axioms.txt), [build result](certification/evidence/result.json) and [export metadata](certification/evidence/export-records.json). The original large raw export is not included.
