# A dynamic law of large numbers for heat transport under cat-map forcing

## Start with the mathematical paper — reader edition, 5 December 2026

- **[English mathematical paper (PDF, 30 pages)](reader-edition/2026-12-05/H2PATH_Reader_Edition.pdf)** — a unified exposition of the model, assumptions, cited strong approximation, path comparison, reference limit, and final theorem.
- **[日本語読解・検証ガイド（PDF、6頁）](reader-edition/2026-12-05/H2PATH_Reading_Guide_JA.pdf)** — the physical question, proof strategy, and points to verify.
- [Editable LaTeX and reproduction instructions](reader-edition/2026-12-05/) · [Compact reading package (ZIP)](reader-edition/downloads/H2PATH_Human_Review_Package_2026-12-05.zip)

The reader edition can be read without Lean. It reorganizes the frozen research record for independent review; it does not change the original model, initial law, common clock, or the full scale range for every fixed α > 4. The one-site strong approximation A retains its cited paper proof and remains unformalized. The final Lean boundary is still `oneSiteSkeletonApprox → catDynamicLLNTarget`. No new Lean rebuild or external expert endorsement is claimed. The original archive and its version DOI below are preserved.

**Reader edition on Zenodo:** [DOI 10.5281/zenodo.24849389](https://doi.org/10.5281/zenodo.24849389) · [Record](https://zenodo.org/records/24849389). Published 5 December 2026, version `public-v2`, creator `xxxxx119` (no affiliation listed). This version archives the reader edition and the repository snapshot at [commit `8ad10e2`](https://github.com/xxxxx119/cat-map-heat-transport/commit/8ad10e201594e642a07028941e1bf3b321814c0d). Subsequent citation and navigation updates to the live branch are outside that snapshot.

**Citation for the reader edition:** xxxxx119 (2026). *A dynamic law of large numbers for heat transport under cat-map forcing* (public-v2) [Preprint]. Zenodo. https://doi.org/10.5281/zenodo.24849389

**Original version on Zenodo (public-v1):** [DOI 10.5281/zenodo.24657701](https://doi.org/10.5281/zenodo.24657701) · [Record](https://zenodo.org/records/24657701). Published 30 November 2026, version `public-v1`, creator `xxxxx119` (no affiliation listed). The DOI identifies the fixed 334-file snapshot at [commit `a924ed9`](https://github.com/xxxxx119/cat-map-heat-transport/commit/a924ed9954ca6bf5b7c39ac56dbe6a90a47842c6), not subsequent changes to the live branch. Independent expert review and priority assessment remain pending.

**Citation for the original version:** xxxxx119 (2026). *A dynamic law of large numbers for heat transport under cat-map forcing* (public-v1) [Preprint]. Zenodo. https://doi.org/10.5281/zenodo.24657701

**Language / 言語:** English (this page) · [日本語で読む](PUBLICATION_JP.md) · [研究概要の全文日本語訳](summary/Japanese_Summary.md)

**H2PATH — preliminary research record.** Mathematical manuscript fixed on 26 November 2026 (submission v3). Independent expert review and priority assessment are pending. This is not a claim of peer-reviewed correctness, an unconditional Lean proof of the final cat theorem, or world-first priority.

This initial GitHub publication records the proposed theorem, assumptions, proof architecture and exact formal verification boundary. The public v1 edition includes the mathematical manuscripts, Lean source tree and selected verification records; see [publication guide](PUBLICATION.md).

## Microscopic model

There are $N\ge3$ sites on a periodic chain with two-component positions and momenta, nearest-neighbour harmonic springs and pinning $\omega>0$.

- Torus automorphism: $M=\begin{pmatrix}2&1\\1&1\end{pmatrix}$, $T(y)=My\bmod1$.
- Observable: $b(y)=\sin(2\pi(y_1+2y_2))$.
- Momentum rotation rate: $\varepsilon^{-1/2}b(y)$, with common cell index $\lfloor\sigma+s/\varepsilon\rfloor$, $0\le\sigma<1$.

The fast points have product Haar law, independent of the initial slow state; the common clock may depend on both. Local energy is

$$
e_i=\frac12\left(|p_i|^2+|q_i-q_{i-1}|^2+\omega^2|q_i|^2\right).
$$

The initial law is supported on total energy $N$ almost surely. The initial mean empirical energy profile converges weakly to a probability measure $\rho$; initial test variances vanish uniformly on the prescribed bounded-derivative periodic test-function unit ball; a single $K_4$ bounds fourth moments of all unit energy-dual linear functionals uniformly in size. The precise original admissibility condition is named `legalInitial` in the frozen manuscript.

## Proposed theorem

Let $\pi_N^{\mathrm{cat}}(t)$ be the empirical energy probability measure at physical time $N^2t$. For every fixed $\alpha>4$, every sequence $0<\varepsilon_N\le N^{-\alpha}$, every finite $T\ge0$ and $\delta>0$, the proposed conclusion is

$$
\lim_{N\to\infty}\mathbb P_N\left\{\sup_{0\le t\le T}d_w\left(\pi_N^{\mathrm{cat}}(t),P_t^*\rho\right)>\delta\right\}=0,
$$

$$
P_t=\exp(2Dt\partial_u^2),\qquad D=\frac{2}{2+\omega^2+\omega\sqrt{\omega^2+4}}.
$$

Here $d_w$ is the summable weighted Fourier distance with each discrepancy truncated at one. The probability refers to the original sample law, including the common clock. The mathematical manuscript identifies this Fourier representation with weak convergence and periodic heat flow.

The initial assumptions have a nonuniform example: density $3/2$ on the left half of the circle and $1/2$ on the right; $q_i=0$, and each momentum component has magnitude $\sqrt{N\rho([i/N,(i+1)/N))}$ with independent fair signs. The energy shell is exact, initial test variances are zero, and $K_4=27/4$ suffices. The limiting initial first sine coefficient is $1/\pi$; finite-size coefficients converge to it.

## Proof architecture

### One-site strong approximation (A)

For every integer $L\ge0$, couple a Haar point $Y$ with a standard Wiener grid $U$, preserving both marginals, with one constant $C$ common to all $L$:

$$
\mathbb E\max_{0\le k\le L}\left|\sum_{i<k}b(M^iY)-U_k/\sqrt2\right|^2\le C[1+\log(2+L)]^4.
$$

The variance rate $1/2$ follows from torus Fourier orthogonality. The model-specific paper argument uses a return-word coding, the finite-window results of Cuny, Dedecker, Korepanov and Merlevède (CDKM), a two-stage Gaussian coupling, Sakhanenko's independent-sum theorem as stated by Zaitsev, and conditional sampling to recover the actual Haar point. The Lean proof term for A is outstanding.

### Law-preserving path comparison

A rotation gauge removes the rough angles. The path comparison retains the original cat marginal and common clock, with a mean-square path error bounded for bounded tests by a constant times

$$
N^4\varepsilon[1+\log(2+C_TN^2/\varepsilon)]^4,
$$

which vanishes over the full stated scale range for $\alpha>4$.

### Wiener reference dynamics

The rotation coefficient is $1/4$. Fixed-mode mean response converges uniformly on the energy shell, over positive scales and compact time intervals; the averaged conditional variance is at most $6K_4/N$; a separate forward current corrector yields the time-modulus estimate. These three conditions supply the reference theorem. Initial concentration, finite time grids, and summable Fourier tails complete the transfer.

## Exact Lean boundary

The frozen development reports the following checked declarations:

```lean
referenceHydroTheorem_proved : ReferenceHydroTheorem
originalSupply_of_skeleton : oneSiteSkeletonApprox → OriginalSupply
cat_lln_of_skeleton : oneSiteSkeletonApprox → catDynamicLLNTarget
```

The reference theorem supplies mean response, variance and time oscillation for the actual Wiener reference process. The latter two declarations explicitly retain A. The Lean target uses the weighted Fourier distance and heat multipliers; the mathematical manuscript identifies these with the usual heat-flow statement. The full cat LLN is therefore **FORMAL_CONDITIONAL**, not an unconditional Lean theorem.

The frozen consolidation's saved verification records report Lean 4.36.0, a source rebuild of 3,588 modules, four terminal module replays, four export checks, and the standard three axioms `propext`, `Classical.choice`, `Quot.sound` for the final declarations. The nonuniform initial-law existence theorem is also checked. These are inherited results, not new checks performed by this GitHub publication.

## References and review

- [Cuny, Dedecker, Korepanov & Merlevède, finite-window results](https://arxiv.org/pdf/2307.12714v2)
- [Zaitsev, Theorem 1 (Sakhanenko's independent-sum coupling)](https://arxiv.org/pdf/math/0304373v1)
- [Canestrari, Liverani & Olla, Heat equation from a deterministic dynamics, v5](https://arxiv.org/abs/2310.13338v5)
- [Komorowski, Olla & Simon, stochastic velocity flips](https://arxiv.org/html/2609.11229v1#S2.SS4)

CLO's expanding-circle-map expectation result and the present proposed time-uniform probability result concern different models and hypotheses. This comparison does not establish general priority or an improvement over every prior theorem. The mathematical manuscript is under external review request; no independent expert endorsement is claimed.

## AI disclosure and version provenance

GPT and Claude assisted in constructing and reviewing mathematical arguments; Codex assisted in Lean implementation and verification. AI review is not a substitute for independent expert review.

Frozen expert-review submission v3 (FIRST-SEND archive), SHA-256:
`15ef34292f1b01c6553cdfb0d555680e78ac3ccaf20b2147a98c3e38481f5603`.

This hash identifies the prior frozen expert-review archive, not the derived public edition. Private correspondence, internal AI audit logs and third-party PDFs are not part of this initial publication.


## Public research files

- [Publication guide](PUBLICATION.md)
- [Three-page English summary (PDF)](summary/English_Summary_revised.pdf)
- [Integrated mathematical manuscript](research/PROOF.md) · [Definitions](research/DEFINITIONS.md)
- [Lean source](research/formal/src) · [Final declarations](research/formal/src/MeanResponse.lean)
- [Proof status](PROOF_STATUS.md) · [Formal scope](certification/FORMAL_SCOPE_EN.md) · [Reproduction guide](REPRODUCE.md)
- [Public manifest](PUBLICATION_MANIFEST.json) · [SHA-256 checksums](SHA256SUMS.txt) · [Citation metadata](CITATION.cff) · [Rights](RIGHTS.md) · [Japanese overview](README_JP.md)

All 324 files from the public v1 archive are included individually in this repository. The original public ZIP has SHA-256 `64836567253920a53acc6d4bf9268441b43796fd24fe2cf4136b66891dd7dcd2`. The GitHub-generated source ZIP is a different container. The public edition omits third-party paper PDFs, private correspondence, internal audit records, external dependency ZIPs, generated ProofWidgets assets and the large raw proof export. Independent expert review and priority assessment remain pending. No new Lean rebuild is claimed.
