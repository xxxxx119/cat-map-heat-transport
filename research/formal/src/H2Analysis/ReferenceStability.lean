import H2Analysis.ReferenceEnergy
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open Set
open scoped BigOperators

namespace H2Path.Model

private theorem energy_nonneg {n : ℕ} (ω : ℝ) (z : State n) : 0 ≤ totalEnergy ω z := by
  unfold totalEnergy energyAt
  positivity

private theorem energyRate_sum_sq_le {n : ℕ} (ω : ℝ) (x y : State n) :
    (∑ i, energyRate ω x y i)^2 ≤ 4*totalEnergy ω x*totalEnergy ω y := by
  have h (t : ℝ) : 0 ≤ totalEnergy ω y*(t*t) + (∑ i, energyRate ω x y i)*t + totalEnergy ω x := by
    have he := energy_nonneg ω (x+t • y)
    simp only [totalEnergy, energyAt_expansion, Finset.sum_add_distrib, ← Finset.mul_sum] at he
    unfold totalEnergy
    linarith
  have hd := discrim_le_zero h
  unfold discrim at hd
  nlinarith only [hd]

/-- In the energy norm, the skew part of the reference dynamics contributes zero to
the growth of a difference. The factor in this bound is independent of the number of sites. -/
theorem referenceCurve_forcing_bound {n : ℕ} (ω : ℝ) (θ η : ℝ → Site n → ℝ)
    (hθ : ∀ i, Continuous (fun t => θ t i)) (hη : ∀ i, Continuous (fun t => η t i))
    (z : State n) (T : ℝ) (hT : 0 ≤ T) (M : ℝ) (hM : 0 ≤ M)
    (hcost : ∀ t ∈ Icc 0 T, let v := referenceCurve ω η hη z T hT t
      totalEnergy ω (referenceVelocity ω (θ t) v - referenceVelocity ω (η t) v) ≤ M)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    totalEnergy ω (referenceCurve ω θ hθ z T hT s - referenceCurve ω η hη z T hT s) ≤ 4*s^2*M := by
  let u := referenceCurve ω θ hθ z T hT
  let v := referenceCurve ω η hη z T hT
  let d := fun t => u t - v t
  let f := fun t => totalEnergy ω (d t)
  let b := fun t => referenceVelocity ω (θ t) (v t) - referenceVelocity ω (η t) (v t)
  let a := fun t => ∑ i, energyRate ω (d t) (b t) i
  have hu := referenceCurve_solves ω θ hθ z T hT
  have hv := referenceCurve_solves ω η hη z T hT
  have hc : ContinuousOn f (Icc 0 T) :=
    (show Continuous (totalEnergy (n := n) ω) by unfold totalEnergy energyAt; fun_prop).comp_continuousOn
      (hu.continuousOn.sub hv.continuousOn)
  have zero : f 0 = 0 := by simp [f,d,u,v,referenceCurve_initial,totalEnergy,energyAt]
  have hd (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt f (a t) t := by
    have hu' := (hu t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hv' := (hv t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have split : referenceVelocity ω (θ t) (u t) - referenceVelocity ω (η t) (v t) =
        referenceVelocity ω (θ t) (d t) + b t := by
      ext i k <;> by_cases hk : k = 0 <;>
        simp [d,b,referenceVelocity,elasticForce,undoClockRotation,hk] <;> ring
    have hh := totalEnergy_curve_derivative ω (hu'.sub hv')
    change HasDerivAt f (∑ i, energyRate ω (d t)
      (referenceVelocity ω (θ t) (u t) - referenceVelocity ω (η t) (v t)) i) t at hh
    have addRate (x y : State n) (i : Site n) :
        energyRate ω (d t) (x+y) i = energyRate ω (d t) x i + energyRate ω (d t) y i := by
      simp [energyRate, Fin.sum_univ_two]; ring
    simpa only [split, addRate, Finset.sum_add_distrib, referenceVelocity_energy_rate, zero_add] using hh
  obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hs.1⟩
    (hc.mono (Icc_subset_Icc_right hs.2))
  have hsmax : f s ≤ f m := hmax ⟨hs.1,le_rfl⟩
  change f s ≤ _
  apply hsmax.trans
  by_cases hfm : 0 < f m
  · have hmpos : 0 < m := lt_of_le_of_ne hm.1 (by rintro rfl; linarith)
    obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope f a hmpos
      (hc.mono (Icc_subset_Icc_right (hm.2.trans hs.2)))
      (fun r hr => hd r ⟨hr.1,hr.2.trans_le (hm.2.trans hs.2)⟩)
    rw [zero,sub_zero,sub_zero] at he
    have hmult : a r * m = f m := (eq_div_iff hmpos.ne').mp he
    have hcs := energyRate_sum_sq_le ω (d r) (b r)
    have hB := hcost r ⟨hr.1.le,hr.2.le.trans (hm.2.trans hs.2)⟩
    have hrmax : f r ≤ f m := hmax ⟨hr.1.le,hr.2.le.trans hm.2⟩
    have hsq : (a r)^2 ≤ 4*f m*M :=
      hcs.trans (mul_le_mul (mul_le_mul_of_nonneg_left hrmax (by norm_num)) hB
        (energy_nonneg _ _) (by positivity))
    have hms : m^2 ≤ s^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hm.2) (add_nonneg hm.1 hs.1)]
    have hlast := mul_le_mul hsq hms (sq_nonneg _) (show 0 ≤ 4*f m*M by positivity)
    rw [← mul_pow, hmult] at hlast
    by_contra! hbad
    nlinarith only [hlast,mul_pos hfm (sub_pos.mpr hbad)]
  · exact (le_of_not_gt hfm).trans (by positivity)

private def fieldSq {n : ℕ} (p : Field n) := ∑ i, ∑ d, (p i d)^2
private def bondField {n : ℕ} (q : Field n) : Field n := fun i d => q i d - q (prev i) d

private theorem energy_eq_fields {n : ℕ} (ω : ℝ) (z : State n) :
    2*totalEnergy ω z = fieldSq z.2 + fieldSq (bondField z.1) + ω^2 * fieldSq z.1 := by
  unfold totalEnergy fieldSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [energyAt, bondField, Fin.sum_univ_two]
  ring

private theorem shift_sq {n : ℕ} (q : Field n) (forward : Bool) :
    fieldSq (fun i => q (if forward then next i else prev i)) = fieldSq q := by
  let e : Site n ≃ Site n := ⟨prev, next, next_prev, prev_next⟩
  cases forward
  · exact Equiv.sum_comp e (fun i => ∑ d, (q i d)^2)
  · exact Equiv.sum_comp e.symm (fun i => ∑ d, (q i d)^2)

private theorem bondField_sq_le {n : ℕ} (q : Field n) : fieldSq (bondField q) ≤ 4*fieldSq q := by
  calc
    _ ≤ ∑ i, ∑ d, (2*(q i d)^2 + 2*(q (prev i) d)^2) := by
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro d _
      change (q i d - q (prev i) d)^2 ≤ _
      nlinarith [sq_nonneg (q i d + q (prev i) d)]
    _ = 2*fieldSq q+2*fieldSq (fun i => q (prev i)) := by
      simp [fieldSq, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = _ := by rw [show fieldSq (fun i => q (prev i)) = _ from shift_sq q false]; ring

private theorem elasticForce_sq_le {n : ℕ} (ω : ℝ) (q : Field n) :
    fieldSq (elasticForce ω q) ≤ 6*fieldSq (bondField q) + 3*ω^4*fieldSq q := by
  let b := bondField q
  calc
    _ ≤ ∑ i, ∑ d, (3*(b (next i) d)^2 + 3*(b i d)^2 + (3*ω^4)*(q i d)^2) := by
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro d _
      have he : elasticForce ω q i d = b (next i) d - b i d - ω^2*q i d := by
        simp [elasticForce,b,bondField,prev_next]; ring
      rw [he]
      nlinarith only [sq_nonneg (b (next i) d + b i d),
        sq_nonneg (b (next i) d + ω^2*q i d),sq_nonneg (b i d - ω^2*q i d)]
    _ = 3*fieldSq (fun i => b (next i)) + 3*fieldSq b + (3*ω^4)*fieldSq q := by
      simp [fieldSq, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = _ := by rw [show fieldSq (fun i => b (next i)) = _ from shift_sq b true]; dsimp [b]; ring

private theorem rotationDiff_sq {θ η δ : ℝ} (h : |θ-η| ≤ δ) (p : Plane) :
    (∑ d, (undoClockRotation θ p d - undoClockRotation η p d)^2) ≤
      4*δ^2*(∑ d, (p d)^2) := by
  let c := Real.cos θ - Real.cos η
  let s := Real.sin θ - Real.sin η
  have cs : c^2 ≤ δ^2 := (sq_le_sq.mpr (by
    rw [abs_of_nonneg (le_trans (abs_nonneg _) h)]
    exact (Real.abs_cos_sub_cos_le _ _).trans h))
  have ss : s^2 ≤ δ^2 := (sq_le_sq.mpr (by
    rw [abs_of_nonneg (le_trans (abs_nonneg _) h)]
    exact (Real.abs_sin_sub_sin_le _ _).trans h))
  have he : (∑ d, (undoClockRotation θ p d - undoClockRotation η p d)^2) =
      (c^2 + s^2)*((p 0)^2+(p 1)^2) := by
    simp [undoClockRotation,Fin.sum_univ_two,c,s]; ring
  rw [he,Fin.sum_univ_two]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg δ]) (by positivity)

private theorem rotated_field_diff_sq {n : ℕ} {θ η : Site n → ℝ} {δ : ℝ}
    (h : ∀ i, |θ i-η i| ≤ δ) (p : Field n) :
    fieldSq (fun i => undoClockRotation (θ i) (p i) - undoClockRotation (η i) (p i)) ≤
      4*δ^2*fieldSq p := by
  unfold fieldSq
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => rotationDiff_sq (h i) (p i))

/-- The difference of two gauged vector fields as an operator on the original energy.
The constant depends only on the pinning and uses the maximum angle displacement over sites. -/
theorem referenceVelocity_angle_energy {n : ℕ} (ω : ℝ) {θ η : Site n → ℝ} {δ : ℝ}
    (h : ∀ i, |θ i-η i| ≤ δ) (z : State n) :
    totalEnergy ω (referenceVelocity ω θ z - referenceVelocity ω η z) ≤
      4*(10+4*ω^2)*δ^2*totalEnergy ω z := by
  let w := referenceVelocity ω θ z - referenceVelocity ω η z
  have hq : fieldSq w.1 ≤ 4*δ^2*fieldSq z.2 :=
    rotated_field_diff_sq (θ := fun i => -θ i) (η := fun i => -η i)
      (fun i => by rw [show -θ i - -η i = -(θ i-η i) by ring, abs_neg]; exact h i) z.2
  have hp : fieldSq w.2 ≤ 4*δ^2*fieldSq (elasticForce ω z.1) :=
    rotated_field_diff_sq h (elasticForce ω z.1)
  have he := energy_eq_fields ω w
  have hz := energy_eq_fields ω z
  have f0 (x : Field n) : 0 ≤ fieldSq x := by unfold fieldSq; positivity
  have e0 := energy_nonneg ω z
  have hE1 : fieldSq z.2 ≤ 2*totalEnergy ω z := by
    linarith [f0 (bondField z.1),mul_nonneg (sq_nonneg ω) (f0 z.1)]
  have hE2 : fieldSq (bondField z.1) ≤ 2*totalEnergy ω z := by
    linarith [f0 z.2,mul_nonneg (sq_nonneg ω) (f0 z.1)]
  have hE3 : ω^2*fieldSq z.1 ≤ 2*totalEnergy ω z := by
    linarith [f0 z.2,f0 (bondField z.1)]
  have hforce : fieldSq (elasticForce ω z.1) ≤ (6+3*ω^2)*(2*totalEnergy ω z) := by
    have hq' := mul_le_mul_of_nonneg_left hE3 (show 0 ≤ 3*ω^2 by positivity)
    nlinarith only [elasticForce_sq_le ω z.1,hE2,hq']
  have hp' := hp.trans (mul_le_mul_of_nonneg_left hforce (by positivity))
  have hq' := hq.trans (mul_le_mul_of_nonneg_left hE1 (by positivity))
  have hq'' := mul_le_mul_of_nonneg_left hq' (show 0 ≤ ω^2 by positivity)
  change totalEnergy ω w ≤ _
  nlinarith only [he,hp',hq',hq'',bondField_sq_le w.1]

/-- Explicit squared response of two reference curves at a physical time, uniformly in
chain length. Both start in the same gauged coordinates. -/
theorem referenceCurve_angle_stability {n : ℕ} (ω : ℝ) (θ η : ℝ → Site n → ℝ)
    (hθ : ∀ i, Continuous (fun t => θ t i)) (hη : ∀ i, Continuous (fun t => η t i))
    (z : State n) (T : ℝ) (hT : 0 ≤ T) {δ : ℝ}
    (hδ : ∀ t ∈ Icc 0 T, ∀ i, |θ t i-η t i| ≤ δ) {s : ℝ} (hs : s ∈ Icc 0 T) :
    totalEnergy ω (referenceCurve ω θ hθ z T hT s - referenceCurve ω η hη z T hT s) ≤
      16*(10+4*ω^2)*s^2*δ^2*totalEnergy ω z := by
  have he := energy_nonneg ω z
  have h := referenceCurve_forcing_bound ω θ η hθ hη z T hT
    (4*(10+4*ω^2)*δ^2*totalEnergy ω z) (by positivity) (fun t ht => by
      simpa only [referenceCurve_totalEnergy ω η hη z T hT ht] using
        referenceVelocity_angle_energy ω (hδ t ht) (referenceCurve ω η hη z T hT t)) hs
  linarith only [h]

end H2Path.Model
