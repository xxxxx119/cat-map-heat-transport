import OscCurrent
import OscModes

noncomputable section
open Set MeasureTheory
namespace H2Path.Model.ResearchQuestion

private theorem osc_energyAt_deriv {n} (ω : ℝ) (i : Site n)
    {z : ℝ → State n} {v : State n} {s : ℝ} (hd : HasDerivAt z v s) :
    HasDerivAt (fun r => energyAt ω (z r) i) (energyRate ω (z s) v i) s := by
  have coord (a : Site n) (d : Fin 2) (p : State n →L[ℝ] Field n) :
      HasDerivAt (fun t => p (z t) a d) (p v a d) s := by
    let L := (ContinuousLinearMap.proj d : Plane →L[ℝ] ℝ).comp
      ((ContinuousLinearMap.proj a : Field n →L[ℝ] Plane).comp p)
    exact L.hasFDerivAt.comp_hasDerivAt s hd
  have hj (d : Fin 2) :
      HasDerivAt (fun t => ((z t).2 i d)^2 + ((z t).1 i d - (z t).1 (prev i) d)^2
          + ω^2 * ((z t).1 i d)^2)
        (2 * ((z s).2 i d * v.2 i d +
         ((z s).1 i d - (z s).1 (prev i) d) * (v.1 i d - v.1 (prev i) d) +
         ω^2 * (z s).1 i d * v.1 i d)) s := by
    have hp := coord i d (ContinuousLinearMap.snd ℝ (Field n) (Field n))
    have hq := coord i d (ContinuousLinearMap.fst ℝ (Field n) (Field n))
    have hm := coord (prev i) d (ContinuousLinearMap.fst ℝ (Field n) (Field n))
    convert (((hp.pow 2).add ((hq.sub hm).pow 2)).add ((hq.pow 2).const_mul (ω^2))) using 1
    · funext t; rfl
    · simp; ring
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun d _ => hj d).div_const 2
  simpa [energyAt, energyRate, ← Finset.mul_sum] using hsum

private theorem osc_energyAt_rotate {n} (ω : ℝ) (θ : Site n → ℝ) (z : State n) (i : Site n) :
    energyAt ω (rotateState θ z) i = energyAt ω z i := by
  simp [energyAt, rotateState, undoClockRotation, Fin.sum_univ_two]
  linear_combination (norm := ring) ((z.2 i 0)^2+(z.2 i 1)^2) * Real.sin_sq_add_cos_sq (θ i)

private theorem osc_gauge_flux {n} (ω : ℝ) (θ : Site n → ℝ) (z : State n) (i : Site n) :
    energyRate ω z (referenceVelocity ω θ z) i =
      bondFlux (rotateState (fun a => -θ a) z) (prev i) -
      bondFlux (rotateState (fun a => -θ a) z) i := by
  simp [energyRate, bondFlux, rotateState, referenceVelocity, elasticForce,
      undoClockRotation, Fin.sum_univ_two, next_prev]
  ring

theorem osc_reference_energy_deriv {n} (ω : ℝ) (θ : ℝ → Site n → ℝ)
    (hθ : ∀ i, Continuous (fun s => θ s i)) (z : State n) {S t : ℝ}
    (hS : 0 ≤ S) (ht : t ∈ Ioo 0 S) (i : Site n) :
    let Z := referenceState ω θ hθ z S hS
    HasDerivAt (fun s => energyAt ω (Z s) i) (bondFlux (Z t) (prev i) - bondFlux (Z t) i) t := by
  let u := referenceCurve ω θ hθ (rotateState (θ 0) z) S hS
  have hu := referenceCurve_solves ω θ hθ (rotateState (θ 0) z) S hS
  have hd := osc_energyAt_deriv ω i ((hu t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  simpa only [referenceState,osc_energyAt_rotate,osc_gauge_flux] using hd

/-- Integrated conservation of each individual site's energy on the given physical
path. Only the gauge ODE is differentiated. -/
theorem osc_reference_local_continuity {n} (ω : ℝ) (θ : ℝ → Site n → ℝ)
    (hθ : ∀ i, Continuous (fun s => θ s i)) (z : State n) {S a b : ℝ}
    (hS : 0 ≤ S) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ S) (i : Site n) :
    let Z := referenceState ω θ hθ z S hS
    energyAt ω (Z b) i - energyAt ω (Z a) i =
      ∫ s in Icc a b, bondFlux (Z s) (prev i) - bondFlux (Z s) i := by
  let Z := referenceState ω θ hθ z S hS
  have hz := (continuousOn_referenceState ω θ hθ z S hS).mono (Icc_subset_Icc ha hb)
  have hc (k : Site n) : Continuous (fun x : State n => bondFlux x k) := by unfold bondFlux; fun_prop
  have he : Continuous (fun x : State n => energyAt ω x i) := by unfold energyAt; fun_prop
  change energyAt ω (Z b) i - energyAt ω (Z a) i = ∫ s in Icc a b, bondFlux (Z s) (prev i) - bondFlux (Z s) i
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab (he.comp_continuousOn hz)
  · intro r hr
    exact (osc_reference_energy_deriv ω θ hθ z hS ⟨ha.trans_lt hr.1,hr.2.trans_le hb⟩ i).hasDerivWithinAt
  · exact (((hc (prev i)).sub (hc i)).comp_continuousOn hz).intervalIntegrable_of_Icc hab

private theorem osc_weighted_flux {n} (j : ℕ) (x : State n) :
    (∑ i, (bondFlux x (prev i)-bondFlux x i)*trigTest j ((↑i.val:ℝ)/size n)) / size n =
    (∑ i, oscModeWeight n j i * bondFlux x i) / (size n)^2 := by
  let c (i : Site n) := trigTest j ((↑i.val:ℝ)/size n)
  have hs : (∑ i, bondFlux x (prev i) * c i) = ∑ i, bondFlux x i * c (next i) := by
    let e : Site n ≃ Site n := ⟨prev,next,next_prev,prev_next⟩
    simpa only [e,Equiv.coe_fn_mk,next_prev] using Equiv.sum_comp e (fun i => bondFlux x i*c (next i))
  have hp : 0 < size n := by unfold size; positivity
  change (∑ i, (bondFlux x (prev i)-bondFlux x i)*c i) / size n =
    (∑ i, (size n*(c (next i)-c i))*bondFlux x i) / (size n)^2
  have h : (∑ i, (bondFlux x (prev i)-bondFlux x i)*c i) =
      ∑ i, (c (next i)-c i)*bondFlux x i := by
    simp only [sub_mul,Finset.sum_sub_distrib,hs,mul_comm (c _) (bondFlux _ _)]
  simp only [h,mul_assoc,← Finset.mul_sum]
  field_simp

theorem continuous_oscWeightedU {n} (ω : ℝ) (a : Site n → ℝ) :
    Continuous (oscWeightedU ω a) := by unfold oscWeightedU oscLocalU oscBond; fun_prop

/-- The original observation on the originally selected horizon. The inverse square
of the lattice size comes from its normalization and the scaled discrete gradient. -/
theorem oscCurrent_decomposition {n} (ω : ℝ) (θ : ℝ → Site n → ℝ)
    (hθ : ∀ i, Continuous (fun s => θ s i)) (z : State n) {S t : ℝ}
    (hS : 0 ≤ S) (ht : t ∈ Icc 0 S) (j : ℕ) :
    let Z := referenceState ω θ hθ z S hS
    observe ω (Z t) (trigTest j) - observe ω (Z 0) (trigTest j) =
      ((∫ s in Icc 0 t, quadraticGenerator ω (oscCorrector (oscModeWeight n j)) (Z s)) -
       2*(∫ s in Icc 0 t, oscWeightedU ω (oscModeWeight n j) (Z s))) / (size n)^2 := by
  let Z := referenceState ω θ hθ z S hS
  let g := quadraticGenerator ω (oscCorrector (oscModeWeight n j))
  let u := oscWeightedU ω (oscModeWeight n j)
  have hz : ContinuousOn Z (Icc 0 t) :=
    (continuousOn_referenceState ω θ hθ z S hS).mono (Icc_subset_Icc_right ht.2)
  have cg : ContinuousOn (fun s => g (Z s)) (Icc 0 t) := (continuous_quadraticGenerator _ _).comp_continuousOn hz
  have cu : ContinuousOn (fun s => u (Z s)) (Icc 0 t) := (continuous_oscWeightedU _ _).comp_continuousOn hz
  have cgu := (cg.sub (cu.const_mul 2)).div_const ((size n)^2)
  have co : Continuous (fun x : State n => observe ω x (trigTest j)) := by unfold observe energyAt; fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 (co.comp_continuousOn hz)
    (f' := fun s => (g (Z s)-2*u (Z s))/(size n)^2) (fun s hs => ?_) (cgu.intervalIntegrable_of_Icc ht.1)
  · rw [intervalIntegral.integral_of_le ht.1,← integral_Icc_eq_integral_Ioc,integral_div,
      integral_sub (cg.integrableOn_Icc) (cu.const_mul 2).integrableOn_Icc,integral_const_mul] at h
    exact h.symm
  · have ds := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      (osc_reference_energy_deriv ω θ hθ z hS ⟨hs.1,hs.2.trans_le ht.2⟩ i).mul_const
        (trigTest j ((↑i.val:ℝ)/size n)))).div_const (size n)
    have hh := osc_weighted_flux j (Z s)
    rw [oscWeighted_fdr ω] at hh
    exact hh ▸ ds.hasDerivWithinAt

end H2Path.Model.ResearchQuestion
