H2PATH
Research summary / 7 December 2026 / public-v3

# A dynamic law of large numbers for heat transport under cat-map forcing

For the specified cat-map-driven harmonic chain, we prove a dynamic law of large numbers for empirical energy under the original initial assumptions for every fixed α > 4. This summary accompanies [reader edition 2](https://doi.org/10.5281/zenodo.24942107), which uses a direct reset construction for the dynamical input. Lean formalizes the three reference-limit conditions and the transfer from a one-site strong approximation to the original cat law. The model-specific proof of that approximation is on paper; its Lean formalization remains open. Novelty remains undetermined, and external review is pending.

## The microscopic model

There are N ≥ 3 sites. The position q and momentum p at each site have two components. Elastic forces are nearest-neighbour differences with harmonic pinning ω > 0. In each cell, an additional force rotates p at rate b(y)/√ε, where b(y) = sin(2π(y₁ + 2y₂)). At a switch all fast coordinates advance by the torus automorphism with matrix ((2, 1), (1, 1)). At physical time s the common cell index is floor(σ + s/ε), with 0 ≤ σ < 1. Each fast point has Haar law, and their product is independent of the initial slow state. The clock may depend on both.

## The macroscopic statement

Let π<sub>N</sub>(s) put mass e<sub>i</sub>(s)/N at i/N on the unit circle. Local energy is half the sum of squared momentum, squared left-bond displacement, and ω² times the squared position. On the shell of total energy N this is a probability measure. For an admissible initial profile ρ, write P<sub>t</sub>ρ for the periodic heat flow with diffusivity 2D(ω), where D(ω) = 2/(2 + ω² + ω√(ω² + 4)).

For every fixed α > 4, every sequence 0 < ε<sub>N</sub> ≤ N<sup>−α</sup>, finite T ≥ 0 and δ > 0,  
Pr { sup<sub>0 ≤ t ≤ T</sub> d(π<sub>N</sub>(N²t), P<sub>t</sub>ρ) > δ } → 0 as N grows.

Lean states the target under the original law, including its common clock, using a summable weighted Fourier distance with each discrepancy truncated at one and the heat multiplier exp(−2Dk²t) for angular wave number k. The paper explains why this distance metrizes weak convergence on the circle and why the multipliers give periodic heat flow.

Admissibility requires the energy shell almost surely and weak convergence of the initial mean profile to ρ. Initial test variances must vanish uniformly on a unit ball of periodic functions with some fixed number of bounded derivatives. One fourth-moment constant must control every normalized energy-dual linear functional at every size.

## A nonuniform initial law

Take density 3/2 on the left half of the circle and 1/2 on the right. Set e<sub>i</sub> = Nρ([i/N,(i+1)/N)), q<sub>i</sub> = 0 and give each momentum component magnitude √e<sub>i</sub> with an independent fair sign. Take product Haar fast variables and σ = 0. The energies sum to N on every sample. The initial observations have zero variance, and the dual fourth-moment bound is 27/4. The first sine coefficient of the limiting initial profile ρ is 1/π. The finite-N initial sine observations converge to this value and can differ from it at finite N.

Model, theorem and initial data · 1 / 3

H2PATH
Research summary / 7 December 2026 / public-v3

# From a single cat orbit to the physical chain

## The approximation required by the theorem

For integer horizon L, let S<sub>k</sub> be the first k sine observations of one Haar orbit, summed in time order. Input A couples this orbit to one standard Wiener grid U. A single finite constant C works for every L, while the joint law may depend on L. Both marginals are prescribed.

E max<sub>0 ≤ k ≤ L</sub> |S<sub>k</sub> − U<sub>k</sub>/√2|² ≤ C [1 + log(2 + L)]⁴.

The variance rate 1/2 follows exactly from Fourier orthogonality on the torus. The maximum and its moment require a separate coupling argument. For L = 0 the only Wiener grid value vanishes almost surely and the cost is zero.

## How the finite-window argument supplies A on paper

A direct reset construction supplies the dynamical input. Put β = (1 + √5)/2 and q = 1/β. At each digit time, independently reset the state to zero with probability q; otherwise flip the state. The last reset in the past determines a stationary two-state chain. A two-sided linear-series coding sends it to Haar measure on the torus, and every second step gives the specified cat map.

Group the reset variables in pairs. A reset in the first m positions of a window makes the retained central digits exact; the failure probability is q<sup>2m</sup>. Geometric series tails contribute O(q<sup>m</sup>). Conditional averaging gives centered approximants bounded by one on a single iid innovation space, with mean error at most (8πβ + 4) exp(−m log β), uniformly in time and window width. This is the independent construction already recorded in [the strong-approximation audit, §2](../research/manuscripts/AUDIT_A_STRONG_APPROXIMATION.md), now adopted by reader revision 2. The frozen return-tower/CDKM presentation is retained as historical material; it is not an input to this route.

For a window of radius m, blocks of length 6m have conditionally independent interiors after their separators are fixed. The two separator contributions to the conditional variance telescope. A first Gaussian coupling is conditional on the separators; a second couples independent Gaussian mixtures. Zaitsev’s statement of Sakhanenko’s theorem supplies both exponential maximal estimates. Measurable selection as in El Karoui–Tan and regular conditional distributions attach these couplings while preserving the existing variables. Taking m proportional to log(2 + L) gives the displayed squared cost. Conditional sampling from the exact finite observation vector recovers a Haar point and its whole orbit law.

[Zaitsev, Theorem 1](https://arxiv.org/pdf/math/0304373v1#page=2)   ·   [El Karoui–Tan, Theorem 2.23(ii)](https://arxiv.org/pdf/1310.3363v1#page=14)

## Using the coupling at diffusive times

The one-site conditional kernel attaches Wiener paths to the fast coordinates under the given law. The slow/Wiener marginal is the required product, and the cat marginal retains the original clock. A rotation of the momenta removes the rough angles from the drift. Energy conservation bounds the resulting comparison using a site average. With bounded tests and a fixed horizon, the mean squared path error is bounded by a constant times N⁴ ε [1 + log(2 + C<sub>T</sub>N²/ε)]⁴. For α > 4 this vanishes throughout the stated ε range. Keeping a finite set of Fourier tests and then bounding the summable tail gives the original weak distance.

One-site coupling and path comparison · 2 / 3

H2PATH
Research summary / 7 December 2026 / public-v3

# Wiener reference dynamics and formal status

At every positive ε, the physical-time angle at one site is √ε B(s/ε)/√2. Its independent increments have variance h/2 over time h. A partition product using these same increments converges pathwise to the existing gauge ODE solution. The one-step quadratic calculation gives rotation coefficient 1/4. Conditional restarting and the product formula for quadratic observables identify the squared martingale increments on the physical filtration.

## Three estimates close the reference theorem

**Mean response.** Evolving a heat-mode quadratic form backward gives the conditional mean for each deterministic initial state. A pinned discrete Green-function calculation identifies the limit with its initial observation multiplied by exp(−2Dk²t), where k is the angular wave number. For fixed mode and T the convergence is uniform in the full energy shell, positive ε and 0 ≤ t ≤ T.

**Variance.** The quadratic product formula yields the bracket along the backward evolution. A dissipation identity integrates the squared matrix commutators over physical time. After averaging over the initial slow law, the mean square around the conditional mean is at most 6K₄/N. The original bound K₄ controls fourth moments of all energy-dual unit linear functionals.

**Time oscillation.** A separate forward current corrector bounds short-interval oscillations. Its martingale maximum, drift and endpoint correction give a modulus estimate for the actual reference paths. Combined with the uniform vanishing of initial test variances and convergence of initial means, these estimates yield the dynamic reference limit.

## Exact boundary in Lean

```lean
referenceHydroTheorem_proved : ReferenceHydroTheorem
originalSupply_of_skeleton : oneSiteSkeletonApprox → OriginalSupply
cat_lln_of_skeleton : oneSiteSkeletonApprox → catDynamicLLNTarget
```

The first declaration supplies the mean-response, variance and time-oscillation conditions for the Wiener reference process. The next two retain the analytic input A. Its paper proof here uses the direct reset construction, Sakhanenko’s theorem as stated by Zaitsev, measurable selection as in El Karoui–Tan, and regular conditional distributions. It has no CDKM or return-tower dependency. A Lean proof term for A remains outstanding. The frozen archive and its build/checker records are unchanged; this edition changes the exposition, not the scope of those machine runs.

## Comparison and review status

CLO prove a quantitative expectation result for expanding circle maps at α > 6. Their corrected v5 normalization gives γ = 1/4 in the present cat covariance calculation, hence D/(2γ) = 2D. Komorowski, Olla and Simon obtain a space-time tested energy LLN for stochastic velocity flips. The present comparison covers these distinct models and conclusions. Priority remains undetermined, and this research has no documented external peer review.

[Canestrari, Liverani & Olla, v5](https://arxiv.org/abs/2310.13338v5)   ·   [Komorowski, Olla & Simon, §2.4](https://arxiv.org/html/2609.11229v1#S2.SS4)

Reference estimates, scope and literature · 3 / 3

