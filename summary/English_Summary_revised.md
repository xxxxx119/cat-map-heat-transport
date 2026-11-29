H2PATH
Research summary / 26 November 2026

# A dynamic law of large numbers for heat transport under cat-map forcing

For the specified cat-map-driven harmonic chain, we prove a dynamic law of large numbers for empirical energy under the original initial assumptions for every fixed α > 4. The proof draws on cited results. Lean formalizes the three conditions needed for the reference hydrodynamic limit and the transfer from a one-site strong approximation to the original cat law. The model-specific proof of this approximation is on paper. Its Lean formalization remains open. Novelty remains undetermined, and the work awaits external review.

## The microscopic model

There are N ≥ 3 sites. The position q and momentum p at each site have two components. Elastic forces are nearest-neighbour differences with harmonic pinning ω > 0. In each cell, an additional force rotates p at rate b(y)/√ε, where b(y) = sin(2π(y₁ + 2y₂)). At a switch all fast coordinates advance by the torus automorphism with matrix ((2, 1), (1, 1)). At physical time s the common cell index is floor(σ + s/ε), with 0 ≤ σ < 1. Each fast point has Haar law, and their product is independent of the initial slow state. The clock may depend on both.

## The macroscopic statement

Let π<sub>N</sub>(s) put mass e<sub>i</sub>(s)/N at i/N on the unit circle. Local energy is half the sum of squared momentum, squared left-bond displacement, and ω² times the squared position. On the shell of total energy N this is a probability measure. For an admissible initial profile ρ, write P<sub>t</sub>ρ for the periodic heat flow with diffusivity 2D(ω), where D(ω) = 2/(2 + ω² + ω√(ω² + 4)).

For every α > 4, 0 < ε<sub>N</sub> ≤ N<sup>−α</sup>, finite T ≥ 0 and δ > 0,  
Pr { sup<sub>0 ≤ t ≤ T</sub> d(π<sub>N</sub>(N²t), P<sub>t</sub>ρ) > δ } → 0 as N grows.

Lean states the target under the original law, including its common clock, using a summable weighted Fourier distance with each discrepancy truncated at one and the heat multiplier exp(−2Dk²t) for angular wave number k. The paper explains why this distance metrizes weak convergence on the circle and why the multipliers give periodic heat flow.

Admissibility requires the energy shell almost surely and weak convergence of the initial mean profile to ρ. Initial test variances must vanish uniformly on a unit ball of periodic functions with some fixed number of bounded derivatives. One fourth-moment constant must control every normalized energy-dual linear functional at every size.

## A nonuniform initial law

Take density 3/2 on the left half of the circle and 1/2 on the right. Set e<sub>i</sub> = Nρ([i/N,(i+1)/N)), q<sub>i</sub> = 0 and give each momentum component magnitude √e<sub>i</sub> with an independent fair sign. Take product Haar fast variables and σ = 0. The energies sum to N on every sample. The initial observations have zero variance, and the dual fourth-moment bound is 27/4. The first sine coefficient of the limiting initial profile ρ is 1/π. The finite-N initial sine observations converge to this value and can differ from it at finite N.

Model, theorem and initial data · 1 / 3

H2PATH
Research summary / 26 November 2026

# From a single cat orbit to the physical chain

## The approximation required by the theorem

For integer horizon L, let S<sub>k</sub> be the first k sine observations of one Haar orbit, summed in time order. Input A couples this orbit to one standard Wiener grid U. A single finite constant C works for every L, while the joint law may depend on L. Both marginals are prescribed.

E max<sub>0 ≤ k ≤ L</sub> |S<sub>k</sub> − U<sub>k</sub>/√2|² ≤ C [1 + log(2 + L)]⁴.

The variance rate 1/2 follows exactly from Fourier orthogonality on the torus. The maximum and its moment require a separate coupling argument. For L = 0 the only Wiener grid value vanishes almost surely and the cost is zero.

## How the finite-window argument supplies A on paper

A two-state coding of the square root of the cat map realizes the Haar orbit. Small cylinder sets for the two-step shift give a first-return partition with exponential tails. Along one return word the torus differences have consistent Euclidean lifts. The stable initial and unstable terminal components bound all intermediate distances, verifying the metric hypotheses in CDKM. The one-sided return-word shift has constant inverse Jacobian on each branch. A zero-word self-loop gives period one for this chosen partition.

The finite-window construction gives an exponentially small mean error for a bounded function of independent innovations. In a window of radius m, blocks of length 6m have conditionally independent interiors after their separators are fixed. The two separator contributions to the conditional variance telescope. This permits a first independent-sum Gaussian coupling conditionally on the separators and a second coupling for independent Gaussian mixtures. Zaitsev’s statement of Sakhanenko’s theorem supplies the exponential maximal estimate in each application. Choosing m proportional to log(2 + L) gives the displayed squared cost. Conditional sampling recovers the actual Haar point from its finite observation vector.

[Cuny, Dedecker, Korepanov & Merlevède, §§2–3](https://arxiv.org/pdf/2307.12714v2#page=4)   ·   [Zaitsev, Theorem 1](https://arxiv.org/pdf/math/0304373v1#page=2)

## Using the coupling at diffusive times

The one-site conditional kernel attaches Wiener paths to the fast coordinates under the given law. The slow/Wiener marginal is the required product, and the cat marginal retains the original clock. A rotation of the momenta removes the rough angles from the drift. Energy conservation bounds the resulting comparison using a site average. With bounded tests and a fixed horizon, the mean squared path error is bounded by a constant times N⁴ ε [1 + log(2 + C<sub>T</sub>N²/ε)]⁴. For α > 4 this vanishes throughout the stated ε range. Keeping a finite set of Fourier tests and then bounding the summable tail gives the original weak distance.

One-site coupling and path comparison · 2 / 3

H2PATH
Research summary / 26 November 2026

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

The first declaration supplies the mean-response, variance and time-oscillation conditions for the Wiener reference process. The next two retain the analytic input A. The paper proof of A uses the finite-window results of CDKM, Sakhanenko’s theorem as stated by Zaitsev, and the model-specific construction on page 2. A Lean proof term for A remains outstanding. The archive’s build and checker records give the scope of each machine run.

## Comparison and review status

CLO prove a quantitative expectation result for expanding circle maps at α > 6. Their corrected v5 normalization gives γ = 1/4 in the present cat covariance calculation, hence D/(2γ) = 2D. Komorowski, Olla and Simon obtain a space-time tested energy LLN for stochastic velocity flips. The present comparison covers these distinct models and conclusions. Priority remains undetermined, and this research has no documented external peer review.

[Canestrari, Liverani & Olla, v5](https://arxiv.org/abs/2310.13338v5)   ·   [Komorowski, Olla & Simon, §2.4](https://arxiv.org/html/2609.11229v1#S2.SS4)

Reference estimates, scope and literature · 3 / 3

