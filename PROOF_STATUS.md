# Proof status

| Item | Status |
|---|---|
| Specified cat-map dynamic LLN for every fixed alpha > 4 | Frozen citation-based mathematical proof manuscript; independent expert review pending |
| A: `oneSiteSkeletonApprox` | Model-specific paper construction using CDKM and the independent-sum theorem as stated by Zaitsev; Lean proof term outstanding |
| `referenceHydroTheorem_proved` | Checked Lean proof of the actual Wiener reference mean response, variance and time oscillation |
| `originalSupply_of_skeleton` | Checked implication from A to `OriginalSupply` |
| `cat_lln_of_skeleton` | Checked implication from A to `catDynamicLLNTarget`; **FORMAL_CONDITIONAL** |
| Nonuniform initial law | Checked existence theorem using one law sequence for all positive pinning parameters |
| Priority, generalization and peer review | Not established |

The inherited full build compiled 3,588 modules (3,370 external and 218 project, including 26 pinned BrownianMotion modules), replayed four terminal modules and checked one export using four checker modes (default Lean and paranoid share a kernel implementation; lean4lean and nanoda are other implementations). The four named declarations' transitive axioms were the standard three. This does not discharge A. The public edition's preparation checked file preservation and digests, not the mathematical proof afresh. See [formal scope](certification/FORMAL_SCOPE_EN.md), [type/axiom output with private path removed](certification/evidence/final-type-axioms.txt), [build result](certification/evidence/result.json) and [export metadata](certification/evidence/export-records.json). The original large raw export is not included.
