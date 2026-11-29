# What the Lean checks establish

The checked cat theorem has one explicit mathematical input, `oneSiteSkeletonApprox`. The paper constructs this finite-horizon coupling for the specified cat map using results on independent sums and a model-specific argument. Its Lean proof term remains open.

| Declaration in `H2Path.Model.ResearchQuestion` | Conclusion checked against the original type |
|---|---|
| `referenceHydroTheorem_proved` | `ReferenceHydroTheorem`, which supplies the three fields of `ReferenceHydroInputs` for the actual Wiener gauge solution. |
| `originalSupply_of_skeleton` | `oneSiteSkeletonApprox → OriginalSupply`. The construction preserves the prescribed original cat marginal, including its common clock. |
| `cat_lln_of_skeleton` | `oneSiteSkeletonApprox → catDynamicLLNTarget`. This implication uses the original initial laws and quantifiers. |

For each fixed nonconstant Fourier mode the three reference estimates control (i) its conditional mean relative to the heat multiplier times the initial observation, uniformly over initial states on the energy shell at the specified time, (ii) the conditional variance averaged over the initial slow law, and (iii) its oscillation in probability on a compact time interval. The underlying `referenceHydroInputs_proved` accepts every positive sequence of scales. The historical wrapper `ReferenceHydroTheorem` uses positive horizons and the scale restrictions in the final cat theorem. The supply construction handles a zero horizon separately. [Actual declarations](../research/formal/src/MeanResponse.lean) · [Three fields](../research/formal/src/H2Analysis/ReferenceHydro.lean) · [Supply and quantifiers](../research/formal/src/H2Analysis/FinalSupply.lean)

The formal cat target bounds the probability that there exists a time in the interval at which an explicit weighted Fourier distance exceeds a given positive threshold. Its comparison coefficients use the multiplier exp(−2Dk²t). The conventional identification of this distance with weak convergence on the circle and of these coefficients with the periodic heat equation is given in the mathematical manuscript. The separate existence declaration `nonuniform_legalInitial_exists` quantifies over a single choice of laws and limiting measure ρ. The exact value 1/π is the integral of the first sine mode against ρ. [Target definition](../research/formal/src/H2Analysis/Model.lean) · [Mathematical identification](../research/DEFINITIONS.md) · [Nonuniform witness](../research/formal/src/ExpectedNonuniformInitial.lean)

## Verification inherited from the frozen release

With Lean 4.36.0 as the fixed toolchain, the final consolidation compiled 3,588 source modules serially (3,370 dependencies and 218 project modules). Four terminal modules underwent kernel replay. Four checks accepted the export rooted at the three declarations above and the nonuniform initial-law existence theorem. The default and paranoid checks share the Lean kernel implementation. The other implementations were lean4lean and nanoda. The exported declarations depend transitively on `propext`, `Classical.choice` and `Quot.sound`. The export SHA-256 is `7bf79f83871e86068243fc9c0720afbefa7ae7e77c044ca25a7cb0fc81882289`. [Original type and axiom output](evidence/final-type-axioms.txt) · [Exported declarations](evidence/export-records.json) · [Original build result](evidence/result.json)

Submission v3 revises the external-facing documents without changing the Lean sources. This public edition preserves the formal sources and the recorded results, with private paths removed from the captured type/axiom output. The compiler, replay and checker results are inherited, not rerun for this edition. The compiler, kernel replay and export checker results above come from that release. The numerical measurements certify the stated scope of the file comparison. Expert assessment of the mathematical argument, application of the cited results and novelty is pending.

