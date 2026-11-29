import H2Analysis.ReferenceStability
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace H2Path.Model

-- Reuse algebraic estimates already established in the frozen stability module.
open private fieldSq bondField energy_eq_fields bondField_sq_le energyRate_sum_sq_le
  energy_nonneg rotationDiff_sq from H2Analysis.ReferenceStability

/-- The squared linear observables of the reference state needed at one site. -/
def siteResponseWeight {n : ℕ} (ω : ℝ) (v : State n) (i : Site n) : ℝ :=
  (∑ d, (elasticForce ω v.1 i d)^2) + (4+ω^2)*(∑ d, (v.2 i d)^2)

theorem siteResponseWeight_nonneg {n : ℕ} (ω : ℝ) (v : State n) (i : Site n) :
    0 ≤ siteResponseWeight ω v i := by unfold siteResponseWeight; positivity

/-- Squared-angle forcing is weighted site by site by the momentum and elastic force
of the reference state. No maximum over sites and no chain-length factor is incurred. -/
theorem weighted_referenceVelocity_energy {n : ℕ} (ω : ℝ) (θ η : Site n → ℝ) (z : State n) :
    totalEnergy ω (referenceVelocity ω θ z - referenceVelocity ω η z) ≤
      2 * ∑ i, (θ i-η i)^2 * siteResponseWeight ω z i := by
  let w := referenceVelocity ω θ z - referenceVelocity ω η z
  have he := energy_eq_fields ω w
  have htotal : 2*totalEnergy ω w ≤ fieldSq w.2 + (4+ω^2)*fieldSq w.1 := by
    nlinarith only [he,bondField_sq_le w.1]
  have hq (i : Site n) : (∑ d, (w.1 i d)^2) ≤ 4*(θ i-η i)^2*(∑ d, (z.2 i d)^2) := by
    have h := rotationDiff_sq (θ := -θ i) (η := -η i) (δ := |θ i-η i|)
      (by rw [show -θ i - -η i = -(θ i-η i) by ring,abs_neg]) (z.2 i)
    simpa only [w,Prod.fst_sub, Pi.sub_apply, referenceVelocity, sq_abs] using h
  have hp (i : Site n) : (∑ d, (w.2 i d)^2) ≤ 4*(θ i-η i)^2*(∑ d, (elasticForce ω z.1 i d)^2) := by
    simpa only [w,Prod.snd_sub, Pi.sub_apply, referenceVelocity, sq_abs] using
      rotationDiff_sq (θ := θ i) (η := η i) le_rfl (elasticForce ω z.1 i)
  have both : fieldSq w.2 + (4+ω^2)*fieldSq w.1 ≤
      4 * ∑ i, (θ i-η i)^2 * siteResponseWeight ω z i := by
    unfold fieldSq
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    have := mul_le_mul_of_nonneg_left (hq i) (show 0 ≤ 4+ω^2 by positivity)
    unfold siteResponseWeight
    linarith only [this,hp i]
  change totalEnergy ω w ≤ _
  linarith only [htotal,both]

private theorem integral_growth {f a g : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hc : ContinuousOn f (Icc 0 s)) (ha : ContinuousOn a (Icc 0 s))
    (hg : ContinuousOn g (Icc 0 s)) (h0 : f 0 = 0)
    (hder : ∀ t ∈ Ioo 0 s, HasDerivAt f (a t) t)
    (hn : ∀ t ∈ Icc 0 s, 0 ≤ g t)
    (hcs : ∀ t ∈ Icc 0 s, (a t)^2 ≤ 4*f t*g t) :
    f s ≤ 4*s*(∫ t in (0:ℝ)..s, g t) := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · simp [h0]
  obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,le_rfl,hs⟩ hc
  apply (hmax ⟨hs,le_rfl⟩).trans
  have hgs := intervalIntegral.integral_nonneg (μ := volume) hs hn
  by_cases hpeak : 0 < f m
  swap
  · exact (le_of_not_gt hpeak).trans (by positivity)
  have sub : Icc (0:ℝ) m ⊆ Icc 0 s := Icc_subset_Icc_right hm.2
  have hi : IntervalIntegrable a volume 0 m := (ha.mono sub).intervalIntegrable_of_Icc hm.1
  have hj : IntervalIntegrable g volume 0 m := (hg.mono sub).intervalIntegrable_of_Icc hm.1
  have fint : (∫ t in (0:ℝ)..m, a t) = f m := by
    simpa [h0] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hm.1 (hc.mono sub)
      (fun t ht => hder t ⟨ht.1, ht.2.trans_le hm.2⟩) hi
  have hpoint (t : ℝ) (ht : t ∈ Icc 0 m) : 2*s*a t ≤ f m + 4*s^2*g t := by
    have hB : (a t)^2 ≤ 4*f m*g t :=
      (hcs t (sub ht)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hmax (sub ht)) (by norm_num)) (hn t (sub ht)))
    by_contra! hbad
    have hsB := mul_le_mul_of_nonneg_left hB (sq_nonneg s)
    nlinarith only [hsB,sq_nonneg (f m-s*a t),mul_pos (sub_pos.mpr hbad) hpeak]
  have hsum := intervalIntegral.integral_mono_on hm.1 (hi.const_mul (2*s))
    ((intervalIntegrable_const (b := m)).add (hj.const_mul (4*s^2))) hpoint
  rw [intervalIntegral.integral_const_mul, fint, intervalIntegral.integral_add intervalIntegrable_const
    (hj.const_mul _), intervalIntegral.integral_const, intervalIntegral.integral_const_mul] at hsum
  simp only [sub_zero,smul_eq_mul] at hsum
  have hms : (∫ t in (0:ℝ)..m, g t) ≤ ∫ t in (0:ℝ)..s, g t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hj
      ((hg.mono (Icc_subset_Icc_left hm.1)).intervalIntegrable_of_Icc hm.2)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hm.2
      (fun t ht => hn t ⟨hm.1.trans ht.1,ht.2⟩))
  have hlast := mul_le_mul_of_nonneg_left hms (show 0 ≤ 4*s^2 by positivity)
  have hmm := mul_le_mul_of_nonneg_right hm.2 hpeak.le
  by_contra! hb
  nlinarith only [hsum,hlast,hmm,mul_pos (sub_pos.mpr hb) hpos]

private theorem velocity_along_continuousOn {n : ℕ} {S : Set ℝ} (ω : ℝ)
    {θ : ℝ → Site n → ℝ} (hθ : ∀ i, Continuous (fun t => θ t i))
    {z : ℝ → State n} (hz : ContinuousOn z S) :
    ContinuousOn (fun t => referenceVelocity ω (θ t) (z t)) S := by
  apply ContinuousOn.prodMk
  all_goals
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro d
    by_cases hd : d = 0 <;> simp [undoClockRotation,elasticForce,hd] <;> fun_prop

set_option maxHeartbeats 900000 in
/-- Integral forcing bound for a pair of trajectories from the same gauged initial state. -/
theorem referenceCurve_integrated_forcing {n : ℕ} (ω : ℝ) (θ η : ℝ → Site n → ℝ)
    (hθ : ∀ i, Continuous (fun t => θ t i)) (hη : ∀ i, Continuous (fun t => η t i))
    (z : State n) (T : ℝ) (hT : 0 ≤ T) {s : ℝ} (hs : s ∈ Icc 0 T) :
    totalEnergy ω (referenceCurve ω θ hθ z T hT s - referenceCurve ω η hη z T hT s) ≤
      4*s*(∫ t in (0:ℝ)..s, let v := referenceCurve ω η hη z T hT t
        totalEnergy ω (referenceVelocity ω (θ t) v - referenceVelocity ω (η t) v)) := by
  let u := referenceCurve ω θ hθ z T hT
  let v := referenceCurve ω η hη z T hT
  let e := fun t => u t-v t
  let b := fun t => referenceVelocity ω (θ t) (v t) - referenceVelocity ω (η t) (v t)
  let f := fun t => totalEnergy ω (e t)
  let a := fun t => ∑ i, energyRate ω (e t) (b t) i
  let g := fun t => totalEnergy ω (b t)
  have hu := referenceCurve_solves ω θ hθ z T hT
  have hv := referenceCurve_solves ω η hη z T hT
  have hc : ContinuousOn e (Icc 0 s) :=
    (hu.continuousOn.sub hv.continuousOn).mono (Icc_subset_Icc_right hs.2)
  have hv' : ContinuousOn v (Icc 0 s) := hv.continuousOn.mono (Icc_subset_Icc_right hs.2)
  have hb : ContinuousOn b (Icc 0 s) :=
    (velocity_along_continuousOn ω hθ hv').sub (velocity_along_continuousOn ω hη hv')
  have hc' : Continuous (totalEnergy (n := n) ω) := by unfold totalEnergy energyAt; fun_prop
  have ha' : Continuous (fun p : State n × State n => ∑ i, energyRate ω p.1 p.2 i) := by
    unfold energyRate; fun_prop
  have hfc : ContinuousOn f (Icc 0 s) := hc'.comp_continuousOn hc
  have hpair : ContinuousOn (fun t => (e t,b t)) (Icc 0 s) := hc.prodMk hb
  have hac : ContinuousOn a (Icc 0 s) := by
    change ContinuousOn ((fun p : State n × State n => ∑ i, energyRate ω p.1 p.2 i) ∘
      fun t => (e t,b t)) (Icc 0 s)
    exact ha'.comp_continuousOn hpair
  have hgc : ContinuousOn g (Icc 0 s) := hc'.comp_continuousOn hb
  change f s ≤ 4*s*∫ t in (0:ℝ)..s, g t
  apply integral_growth (f := f) (a := a) (g := g) hs.1 hfc hac hgc
  · change totalEnergy ω (referenceCurve ω θ hθ z T hT 0 - referenceCurve ω η hη z T hT 0) = 0
    rw [referenceCurve_initial,referenceCurve_initial,sub_self]
    simp [totalEnergy,energyAt]
  ·
    intro t ht
    have hmem : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le.trans hs.2⟩
    have nh := Icc_mem_nhds ht.1 (ht.2.trans_le hs.2)
    have h := totalEnergy_curve_derivative ω (((hu t hmem).hasDerivAt nh).sub ((hv t hmem).hasDerivAt nh))
    have split : referenceVelocity ω (θ t) (u t) - referenceVelocity ω (η t) (v t) =
        referenceVelocity ω (θ t) (e t) + b t := by
      ext i d <;> by_cases hd : d = 0 <;>
        simp [e,b,referenceVelocity,elasticForce,undoClockRotation,hd] <;> ring
    have addRate (x y : State n) (i : Site n) : energyRate ω (e t) (x+y) i =
        energyRate ω (e t) x i + energyRate ω (e t) y i := by simp [energyRate,Fin.sum_univ_two]; ring
    change HasDerivAt (fun t => totalEnergy ω (e t)) (∑ i, energyRate ω (e t)
      (referenceVelocity ω (θ t) (u t) - referenceVelocity ω (η t) (v t)) i) t at h
    simpa only [split,addRate,Finset.sum_add_distrib,referenceVelocity_energy_rate,zero_add] using h
  · exact fun t _ => energy_nonneg ω (b t)
  · exact fun t _ => energyRate_sum_sq_le ω (e t) (b t)

end H2Path.Model
