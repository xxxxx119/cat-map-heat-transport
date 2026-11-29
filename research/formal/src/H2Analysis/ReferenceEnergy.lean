import H2Analysis.ReferenceFlow
import H2Analysis.Unique

noncomputable section
open Set
namespace H2Path.Model

theorem totalEnergy_rotateState {n : ℕ} (ω : ℝ) (θ : Site n → ℝ) (z : State n) :
    totalEnergy ω (rotateState θ z) = totalEnergy ω z := by
  apply Finset.sum_congr rfl
  intro i _
  simp [energyAt, rotateState, undoClockRotation, Fin.sum_univ_two]
  linear_combination (norm := ring)
    ((z.2 i 0)^2+(z.2 i 1)^2) * Real.sin_sq_add_cos_sq (θ i)

theorem referenceVelocity_energy_rate {n : ℕ} (ω : ℝ) (θ : Site n → ℝ) (z : State n) :
    (∑ i : Site n, energyRate ω z (referenceVelocity ω θ z) i) = 0 := by
  let w := rotateState (fun i => -θ i) z
  have flux (i : Site n) : energyRate ω z (referenceVelocity ω θ z) i =
      bondFlux w (prev i) - bondFlux w i := by
    simp [energyRate, bondFlux, w, rotateState, referenceVelocity, elasticForce,
      undoClockRotation, Fin.sum_univ_two, next_prev]
    ring
  simp_rw [flux]
  rw [Finset.sum_sub_distrib]
  let e : Site n ≃ Site n := ⟨prev, next, next_prev, prev_next⟩
  exact sub_eq_zero.mpr (Equiv.sum_comp e (bondFlux w))

theorem referenceCurve_totalEnergy {n : ℕ} (ω : ℝ) (θ : ℝ → Site n → ℝ)
    (hθ : ∀ i, Continuous (fun t => θ t i)) (z : State n) (T : ℝ) (hT : 0 ≤ T)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    totalEnergy ω (referenceCurve ω θ hθ z T hT s) = totalEnergy ω z := by
  let u := referenceCurve ω θ hθ z T hT
  let f := fun t => totalEnergy ω (u t)
  have hu := referenceCurve_solves ω θ hθ z T hT
  have hf : Continuous (totalEnergy (n := n) ω) := by unfold totalEnergy energyAt; fun_prop
  have hc : ContinuousOn f (Icc 0 s) :=
    (hf.comp_continuousOn hu.continuousOn).mono (Icc_subset_Icc_right hs.2)
  suffices H : f s = f 0 from H.trans (congrArg (totalEnergy ω) (referenceCurve_initial ω θ hθ z T hT))
  rcases eq_or_lt_of_le hs.1 with h0 | hpos
  · rw [h0]
  have hd (t : ℝ) (ht : t ∈ Ioo 0 s) : HasDerivAt f 0 t := by
    have hTt := ht.2.trans_le hs.2
    have h := (hu t ⟨ht.1.le,hTt.le⟩).hasDerivAt (Icc_mem_nhds ht.1 hTt)
    simpa only [f,u,referenceVelocity_energy_rate] using totalEnergy_curve_derivative ω h
  obtain ⟨t,_,he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hpos hc hd
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr hpos.ne'))

/-- Physical reference trajectories preserve the original pinned elastic energy for every
continuous driver, including paths without classical derivatives. -/
theorem referenceState_totalEnergy {n : ℕ} (ω : ℝ) (θ : ℝ → Site n → ℝ)
    (hθ : ∀ i, Continuous (fun t => θ t i)) (z : State n) (T : ℝ) (hT : 0 ≤ T)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    totalEnergy ω (referenceState ω θ hθ z T hT s) = totalEnergy ω z := by
  rw [referenceState, totalEnergy_rotateState, referenceCurve_totalEnergy ω θ hθ _ T hT hs,
    totalEnergy_rotateState]

end H2Path.Model
