# Editorial and verification scope

Date: 5 December 2026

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
- The adopted finite-window route retains CDKM. The optional alternate route is not substituted.
- The reference variance statement remains 6 K₄/N. The energy-coordinate calculation also explains the older stronger paper bound 4 K₄/N.
- The mean-response argument establishes the qualitative uniform limit needed by the final theorem; no sharper rate is claimed as a newly formalized result.
- Mean response is uniform over all shell states. Variance and oscillation are evaluated under the admissible slow law.
- The original common clock may depend on the fast and slow initial values. The phase-zero driver pair is independent of the slow initial state.
- No external peer review, novelty certification, new Lean build, or new public release is asserted by this edition.

## Executed checks

The companion JSON files record the executed source-preservation, document, and finite algebra checks. The finite algebra checks concern exact polynomial identities at three finite sizes and two coefficient identities; their success does not verify the infinite sequence of models, strong coupling, or time-maximal convergence.

The new exposition was cross-read against the fixed research sources, and specific sign, notation, and reference issues found during editing were corrected. This is an AI-assisted editorial review, not a replacement for independent expert verification. The full mathematical reasoning is in the paper; a reviewer can disagree with or challenge any claimed bridge directly.
