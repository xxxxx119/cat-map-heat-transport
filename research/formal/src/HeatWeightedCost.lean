import HeatWeightedMean

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace H2Path.Model.ResearchQuestion

theorem continuous_weightedHeatValue {n} {ι : Type*} [Fintype ι] (B : ι → BilinearForm n)
    (c : ℝ → ι → ℝ) (r : ℝ) : Continuous (weightedHeatValue B c r) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_quadraticValue (B i))

theorem weightedHeatValue_sq {n} {ι : Type*} [Fintype ι] (B : ι → BilinearForm n)
    (c : ℝ → ι → ℝ) (r : ℝ) (x : State n) :
    weightedHeatValue B c r x ^ 2 = ∑ ij : ι × ι, (c r ij.1*c r ij.2)*productValue (B ij.1) (B ij.2) x := by
  simp only [weightedHeatValue,pow_two,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum,productValue]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem weightedHeatBracket_prod {n} {ι : Type*} [Fintype ι] (B : ι → BilinearForm n)
    (c : ℝ → ι → ℝ) (r : ℝ) (x : State n) :
    weightedHeatBracket B c r x = ∑ ij : ι × ι, (c r ij.1*c r ij.2)*quadraticBracket (B ij.1) (B ij.2) x := by
  simp [weightedHeatBracket,Fintype.sum_prod_type]

private theorem pair_square_cancel {ι : Type*} [Fintype ι] (c dc F G : ι → ℝ) (Q : ι → ι → ℝ)
    (h : ∑ i, (dc i * F i + c i * G i) = 0) :
    ∑ i, ∑ j, ((dc i*c j+c i*dc j)*(F i*F j) +
      (c i*c j)*(F i*G j+F j*G i+Q i j)) = ∑ i, ∑ j, c i*c j*Q i j := by
  calc
    _ = ∑ i, ∑ j, ((dc i*F i+c i*G i)*(c j*F j) +
        (c i*F i)*(dc j*F j+c j*G j) + c i*c j*Q i j) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum] at h ⊢
      rw [h]
      simp

theorem heat_first_mean {n} {ι : Type*} [Fintype ι] {ω ε : ℝ} (hω : 0 < ω) (he : 0 < ε)
    (z : State n) (B : ι → BilinearForm n) (hB : ∀ i x y, B i x y = B i y x)
    (c dc : ℝ → ι → ℝ) (hc : ∀ i r, HasDerivAt (fun v => c v i) (dc r i) r)
    {τ : ℝ} (hτ : 0 ≤ τ) (cancel : ∀ r ∈ Icc 0 τ, ∀ x, ∑ i,
      (dc r i * quadraticValue (B i) x + c r i * quadraticGenerator ω (B i) x) = 0)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    (∫ b, weightedHeatValue B c t (drivenPath ω ε z τ hτ t b) ∂siteWienerLaw n) =
      weightedHeatValue B c 0 z := by
  have H := heat_weighted_dynkin hω ε z hτ (fun i => quadraticValue (B i))
    (fun i => quadraticGenerator ω (B i)) (fun i => continuous_quadraticValue (B i))
    (fun i => continuous_quadraticGenerator ω (B i))
    (fun i _ ht => reference_dynkin_expectation hω he z (B i) (hB i) hτ ht)
    c dc hc (fun _ _ => 0) (by simpa only [integral_zero] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℝ)) (Icc 0 τ))) cancel ht
  apply sub_eq_zero.mp
  simpa only [weightedHeatValue,integral_zero] using H

theorem heat_second_mean {n} {ι : Type*} [Fintype ι] {ω ε : ℝ} (hω : 0 < ω) (he : 0 < ε)
    (z : State n) (B : ι → BilinearForm n) (hB : ∀ i x y, B i x y = B i y x)
    (c dc : ℝ → ι → ℝ) (hc : ∀ i r, HasDerivAt (fun v => c v i) (dc r i) r)
    {τ : ℝ} (hτ : 0 ≤ τ) (cancel : ∀ r ∈ Icc 0 τ, ∀ x, ∑ i,
      (dc r i * quadraticValue (B i) x + c r i * quadraticGenerator ω (B i) x) = 0)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    (∫ b, weightedHeatValue B c t (drivenPath ω ε z τ hτ t b)^2 ∂siteWienerLaw n) -
      weightedHeatValue B c 0 z ^ 2 =
        ∫ r in Icc 0 t, ∫ b, weightedHeatBracket B c r (drivenPath ω ε z τ hτ r b) ∂siteWienerLaw n := by
  let M (r : ℝ) (b) := drivenPath ω ε z τ hτ r b
  let a (r : ℝ) (ij : ι × ι) := c r ij.1 * c r ij.2
  let da (r : ℝ) (ij : ι × ι) := dc r ij.1 * c r ij.2 + c r ij.1 * dc r ij.2
  let Q := fun ij : ι × ι => quadraticBracket (B ij.1) (B ij.2)
  have ha (ij : ι × ι) (r : ℝ) : HasDerivAt (fun v => a v ij) (da r ij) r :=
    (hc ij.1 r).mul (hc ij.2 r)
  have hQ (ij : ι × ι) : Continuous (Q ij) := continuous_quadraticBracket _ _
  have hq : ContinuousOn (fun r => ∫ b, weightedHeatBracket B c r (M r b) ∂siteWienerLaw n) (Icc 0 τ) := by
    have H : ContinuousOn (fun r => ∑ ij, a r ij * ∫ b, Q ij (M r b) ∂siteWienerLaw n) (Icc 0 τ) :=
      continuousOn_finsetSum _ fun ij _ => (continuous_iff_continuousAt.mpr
        (fun r => (ha ij r).continuousAt)).continuousOn.mul ((reference_observable_integral hω ε z hτ (hQ ij)).2)
    apply H.congr
    intro r hr
    simp only [weightedHeatBracket_prod]
    exact heat_mean_finset hω ε z hτ hr (a r) Q hQ
  have res (r : ℝ) (hr : r ∈ Icc 0 τ) (x : State n) :
      (∑ ij : ι × ι, (da r ij * productValue (B ij.1) (B ij.2) x +
        a r ij * productGenerator ω (B ij.1) (B ij.2) x)) = weightedHeatBracket B c r x := by
    simp only [a,da,weightedHeatBracket,Fintype.sum_prod_type,productValue,productGenerator]
    exact pair_square_cancel _ _ _ _ _ (cancel r hr x)
  have H := heat_weighted_dynkin hω ε z hτ (fun ij : ι × ι => productValue (B ij.1) (B ij.2))
    (fun ij => productGenerator ω (B ij.1) (B ij.2)) (fun _ => continuous_productValue _ _)
    (fun _ => continuous_productGenerator _ _ _) (fun ij _ hr => fixedInitial_product_expectation
      hω he z _ _ (hB ij.1) (hB ij.2) hτ hr) a da ha _ hq res ht
  simpa only [weightedHeatValue_sq,a] using H

theorem heat_fixed_cost {n} {ι : Type*} [Fintype ι] {ω ε : ℝ} (hω : 0 < ω) (he : 0 < ε)
    (z : State n) (B : ι → BilinearForm n) (hB : ∀ i x y, B i x y = B i y x)
    (c dc : ℝ → ι → ℝ) (hc : ∀ i r, HasDerivAt (fun v => c v i) (dc r i) r)
    {τ : ℝ} (hτ : 0 ≤ τ) (cancel : ∀ r ∈ Icc 0 τ, ∀ x, ∑ i,
      (dc r i * quadraticValue (B i) x + c r i * quadraticGenerator ω (B i) x) = 0)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    (∫ b, (weightedHeatValue B c t (drivenPath ω ε z τ hτ t b) - weightedHeatValue B c 0 z)^2 ∂siteWienerLaw n) =
      ∫ r in Icc 0 t, ∫ b, weightedHeatBracket B c r (drivenPath ω ε z τ hτ r b) ∂siteWienerLaw n := by
  let V := fun b => weightedHeatValue B c t (drivenPath ω ε z τ hτ t b)
  let A := weightedHeatValue B c 0 z
  have m1 : (∫ b, V b ∂siteWienerLaw n) = A := heat_first_mean hω he z B hB c dc hc hτ cancel ht
  have m2 := heat_second_mean hω he z B hB c dc hc hτ cancel ht
  have hi : Integrable V (siteWienerLaw n) := (reference_observable_integral hω ε z hτ
    (continuous_weightedHeatValue B c t)).1 t ht
  have hs : Integrable (fun b => V b ^ 2) (siteWienerLaw n) := (reference_observable_integral hω ε z hτ
    ((continuous_weightedHeatValue B c t).pow 2)).1 t ht
  change (∫ b, (V b - A)^2 ∂siteWienerLaw n) = _
  rw [←m2]
  change _ = (∫ b, V b^2 ∂siteWienerLaw n) - A^2
  simp_rw [show ∀ b, (V b-A)^2 = (V b^2-(2*A)*V b)+A^2 by intro; ring]
  have hd : Integrable (fun b => V b^2-(2*A)*V b) (siteWienerLaw n) := hs.sub (hi.const_mul _)
  rw [integral_add hd (integrable_const (A^2)),integral_sub hs (hi.const_mul (2*A)),
    integral_const_mul,m1,integral_const,probReal_univ,one_smul]
  ring

end H2Path.Model.ResearchQuestion
