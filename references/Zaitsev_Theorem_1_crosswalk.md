# The independent coupling used in the one-site cat approximation

**Source.** A. Yu. Zaitsev, *Estimates for the Strong Approximation in Multidimensional Central Limit Theorem*, Proceedings of the ICM, Beijing 2002, vol. III, pp. 107–116. Theorem 1 on printed p. 108 attributes the result to Sakhanenko [24]. The arXiv posting is dated 24 April 2003. The attached PDF has 10 pages. On PDF page 2, the upper display defines the discrepancy, the lower half defines \(\mathcal S_1(\tau)\), and Theorem 1 ends with (1.1). The check used this rendering of the saved PDF. [Official PDF](https://arxiv.org/pdf/math/0304373#page=2) · [Version history](https://arxiv.org/abs/math/0304373)

**File identity.** The requested URL and the separate versioned download both returned HTTP 200 and 149,875 bytes. Each file has SHA-256 **b1d1c10ebc87adf97c3a49fa5c16938c78b78b837ff207e8fde497d41e2cdf8d**. The fixed PC manuscript compared here has SHA-256 **0f128c3c55dcc78bf378330666e6da2956411b45fa3681dcadbf5a1bfdd78526**. [Versioned PDF](https://arxiv.org/pdf/math/0304373v1) · [PC manuscript](../research/manuscripts/H2PATH_PC_AUDIT_1_proof.md)

### What the cited theorem supplies

For a finite family of independent real inputs \(D_1,\ldots,D_n\), choose **one** \(\tau>0\). Each input must satisfy
\[
 \mathbb E D_i=0,\qquad
 \mathbb E\!\left[|D_i|^3 e^{|D_i|/\tau}\right]\le \tau\,\mathbb E D_i^2 .
\]
These are the defining conditions for \(\mathcal L(D_i)\in\mathcal S_1(\tau)\). On a common probability space the theorem constructs a sequence of independent copies in law \(X_i\) with the prescribed respective marginals and a sequence of independent centered Gaussian variables \(G_i\) with \(\mathbb E G_i^2=\mathbb E D_i^2\). Independence within each sequence fixes its product marginal. The joint law *between* the two sequences is chosen by the coupling. The \(D_i\) can have different laws and variances. Writing
\[
 V^2=\sum_{i=1}^n\mathbb E D_i^2,\qquad
 \Delta=\max_{1\le k\le n}\left|\sum_{i=1}^k (X_i-G_i)\right|,
\]
(1.1) gives \(\mathbb E e^{c\Delta/\tau}\le1+V/\tau\) for an absolute positive constant \(c\). A zero-variance input is zero almost surely and can equivalently be omitted and reinserted in both sequences. [Zaitsev, p. 108, Thm 1 and (1.1)](https://arxiv.org/pdf/math/0304373v1#page=2)

### Where the hypotheses are verified

The notation below follows the fixed PC manuscript. The window half-width is \(m\ge1\), the length in grid steps is \(L\ge1\), \(J=\lceil L/(6m)\rceil\), and \(C_b=\|b\|_\infty=1\) for the specified sine observable. The \(6m\)-step blocks are built from the finite-window process. Independent innovations supply disjoint separator vectors \(\eta_0,\ldots,\eta_J\) and interior vectors \(\chi_0,\ldots,\chi_{J-1}\). PC §§5.1–5.2 split a block into a left part, a center and a right part.

| Requirement | First application, PC §5.3 | Second application, PC §§5.4–5.5 |
|---|---|---|
| Actual inputs and law for the application | Fix all separators \(\eta\). Take \(\Gamma_0=\sqrt{\ell(\eta_0)}\,g_0\) with independent standard normal \(g_0\), followed by the centered interior block sums \(Y_0,\ldots,Y_{J-1}\). | Use the unconditional variables \(A_j=\mu(\eta_j)+W^\eta(T_{j+1})-W^\eta(T_j)\), where \(T_j=\sum_{i<j}v_0(\eta_i)\). |
| Independence | Given \(\eta\), each \(Y_j\) reads only \(\chi_j\). The interiors and the auxiliary normal are conditionally independent. | Given \(\eta\), the Wiener increments are over disjoint deterministic clock intervals. The conditional characteristic function factors with \(j\)-th factor \(\exp(it_j\mu(\eta_j)-t_j^2 v_0(\eta_j)/2)\). Integrating over iid \(\eta_j\) gives iid \(A_j\). |
| Centering | The left and right terms have their conditional means removed. The center reads the interior, has mean zero and is independent of the separators. The auxiliary normal has conditional mean zero. | The mean given the separators is \(\mu(\eta_j)\). Its unconditional mean is zero since both boundary mean contributions \(\lambda_1,\lambda_3\) have mean zero. |
| Gaussian variances | Match \(\ell(\eta_0)\) and \(v(\eta_j,\eta_{j+1})=\operatorname{Var}(Y_j\mid\eta)\), respectively. Their cumulative clock \(Q_l=\ell(\eta_0)+\sum_{j<l}v(\eta_j,\eta_{j+1})\) equals \(T_l+\ell(\eta_l)\) by the exact variance identity. | Match \(\operatorname{Var}(A_j)=\mathbb Ev_0(\eta_j)+\mathbb E\mu(\eta_j)^2=6m\sigma_m^2\). PC §5.5 obtains the last equality by counting pairs at each lag inside one block and across its neighboring boundary. |
| Moment condition at a common scale | The centered blocks satisfy \(\lvert Y_j\rvert\le10C_bm\). The conditional Gaussian \(\Gamma_0\) has standard deviation bounded by \(10C_bm\). | The conditional normal shifts have \(\lvert\mu\rvert\le4C_bm\) and standard deviations \(\sqrt{v_0}\le10C_bm\). Averaging these conditional laws gives the centered mixture to which (1.1) applies. |
| Preservation of the required marginals | PC §4 selects the coupling measurably in the separators and disintegrates it over its input. Thus the new Gaussian coordinates can be attached to the existing variables. Filling intervals between the variance-clock times gives a conditionally standard Wiener process. | Disintegration over the \(A\)-vector appends the second coupling to the same space, preserving the first joint law and its error estimate. The Gaussian increments now have the calibrated common variance. |

The conditional construction, clock change and disintegrations are steps of the model proof. Their details and the return to the original Haar law are in the [PC manuscript, §§4–8](../research/manuscripts/H2PATH_PC_AUDIT_1_proof.md).

### One scale for the bounded and mixed summands

Take \(D=\max(1,10C_b)\). If a centered summand \(Z\) satisfies \(|Z|\le Dm\), then
\[
 \mathbb E|Z|^3 e^{|Z|/(Cm)}\le Dm\,e^{D/C}\,\mathbb E Z^2.
\]
Taking \(C\) sufficiently large compared with \(D\) gives the stated condition, including at zero variance. This calculation applies under each fixed environment. [PC §3, bounded variables](../research/manuscripts/H2PATH_PC_AUDIT_1_proof.md)

For the mixture calculation (GM), write a summand conditionally in law as \(m(t+vG)\), where \(G\) is standard normal, \(|t|,v\le D\) and \(v\ge0\). Choose \(u>0\) with \(uD\le1\). The inequality \(|t+vG|^3\le4(|t|^3+v^3|G|^3)\), the bounds \(|t|^3\le Dt^2,\ v^3\le Dv^2\), and the finiteness of \(\mathbb E e^{|G|}\) and \(\mathbb E |G|^3 e^{|G|}\) give a constant \(K_D\), uniform in \(t,v,u\), for which
\[
 \mathbb E_G |t+vG|^3 e^{u|t+vG|}\le K_D(t^2+v^2).
\]
Also \(\mathbb E_G(t+vG)^2=t^2+v^2\). Choose \(uK_D\le1\), multiply by \(m^3\), and average over the mixing law to obtain the Sakhanenko inequality at \(\tau=m/u\). The same bound covers the first auxiliary normal by setting \(t=0\). A single \(C\) is obtained by taking the larger of the bounded-input constant and \(1/u\). Increasing \(C\) reduces the exponential weight and increases the allowed right-hand side. Thus both stages use \(\tau=Cm\), with \(C\) depending only on \(C_b\), uniformly over windows, lengths, separator values, and the mixing laws, even when variances are arbitrarily small. [PC §3, GM, and §6](../research/manuscripts/H2PATH_PC_AUDIT_1_proof.md)

### How the exponential bound enters A

In each application \(V/\tau=O(\sqrt{J+1})\). Markov's inequality applied to (1.1) and integration of the resulting exponential tail give \(\|\Delta\|_2=O(m\log(J+2))\). The PC manuscript uses the variance-clock correction, Gaussian interpolation and the bounded incomplete block to obtain a maximal \(L^2\) error \(O(m\log(2+L))\) for the finite-window process. It then controls the window truncation, corrects its variance rate to the cat value \(1/2\), chooses \(m\) on the order of \(\log(2+L)\), and restores the original Haar point. Squaring gives the finite-grid maximal second-moment bound \(C_A(1+\log(2+L))^4\) with \(C_A\) chosen before \(L\). At \(L=0\) the zero-time Wiener value and the empty sum both vanish. These last steps are the cat-specific application in the paper proof of A. The archived Lean implication still takes A as its input. [Fixed citation audit](../research/A_CITATION_AUDIT.md) · [Integrated proof](../research/PROOF.md)

