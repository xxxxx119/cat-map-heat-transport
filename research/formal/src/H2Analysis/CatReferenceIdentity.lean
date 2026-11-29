import H2Analysis.ReferenceFlow
import H2Analysis.Unique

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace H2Path.Model

theorem continuous_clockAngle (y : Plane) (ε σ : ℝ) : Continuous (clockAngle y ε σ) := by
  let f := fun v : ℝ => orbitSignal y (σ+v/ε) / Real.sqrt ε
  have hm : Measurable f := ((measurable_of_countable
    (f := fun k : ℕ => observable (catMap^[k] y))).comp
    ((continuous_const.add (continuous_id.div_const ε)).measurable.nat_floor)).div_const _
  apply intervalIntegral.continuous_primitive (f := f)
  intro a b
  apply IntegrableOn.intervalIntegrable
  apply Measure.integrableOn_of_bounded (M := 1 / Real.sqrt ε)
    (isCompact_uIcc.measure_lt_top.ne) hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro s
  change |orbitSignal y (σ+s/ε) / Real.sqrt ε| ≤ _
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (Real.sqrt_nonneg _)

private theorem continuous_rotating {n : ℕ} (θ : ℝ → Site n → ℝ)
    (hθ : ∀ i, Continuous (fun t => θ t i)) {z : ℝ → State n} (hz : Continuous z) :
    Continuous (fun t => rotateState (θ t) (z t)) := by
  refine hz.fst.prodMk (continuous_pi fun i => continuous_pi fun d => ?_)
  change Continuous (fun t => undoClockRotation (θ t i) ((z t).2 i) d)
  by_cases hd : d = 0 <;> simp only [undoClockRotation, hd, ite_true, ite_false] <;> fun_prop

private theorem continuous_velocity_along {n : ℕ} (ω : ℝ) (θ : ℝ → Site n → ℝ)
    (hθ : ∀ i, Continuous (fun t => θ t i)) {u : ℝ → State n} (hu : Continuous u) :
    Continuous (fun t => referenceVelocity ω (θ t) (u t)) := by
  apply Continuous.prodMk
  all_goals
    apply continuous_pi
    intro i
    apply continuous_pi
    intro d
    by_cases hd : d = 0 <;> simp [undoClockRotation, elasticForce, hd] <;> fun_prop

/-- A continuous state curve whose velocity extends continuously across the switching
times satisfies the integral equation and thus the gauged ODE at the switches too. -/
private theorem remove_clock_switches {n : ℕ} {u v : ℝ → State n} {σ ε : ℝ}
    (hσ : 0 ≤ σ) (hε : 0 < ε) (hu : Continuous u) (hv : Continuous v)
    (hd : ∀ s, 0 < s → (∀ k : ℕ, σ+s/ε ≠ (k:ℝ)) → HasDerivAt u (v s) s) :
    ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt u (v s) (Ici 0) s := by
  let g := fun t => u 0 + ∫ r in (0:ℝ)..t, v r
  have hg (t : ℝ) : HasDerivAt g (v t) t := by
    exact (intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 t)
      hv.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt).const_add _
  have hcont : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hprobe (L : State n →L[ℝ] ℝ) : ∀ t ∈ Ici (0 : ℝ), L (u t - g t) = 0 := by
    intro t ht
    have h0 := const_between_clock_switches (f := fun t => L (u t - g t)) hσ hε
      (L.continuous.comp (hu.sub hcont)).continuousOn (fun s hs hreg => by
        have h' := L.hasFDerivAt.comp_hasDerivAt s ((hd s hs hreg).sub (hg s))
        change HasDerivAt (fun t => L (u t - g t)) (L (v s - v s)) s at h'
        simpa only [sub_self, map_zero] using h') t ht
    simpa [g] using h0
  have heq : EqOn u g (Ici 0) := by
    intro t ht
    have comp (p : State n →L[ℝ] Field n) (i : Site n) (d : Fin 2) :
        (p (u t - g t)) i d = 0 :=
      hprobe ((ContinuousLinearMap.proj d : Plane →L[ℝ] ℝ).comp
        ((ContinuousLinearMap.proj i : Field n →L[ℝ] Plane).comp p)) t ht
    apply Prod.ext <;> funext i d
    · exact sub_eq_zero.mp (comp (ContinuousLinearMap.fst ℝ _ _) i d)
    · exact sub_eq_zero.mp (comp (ContinuousLinearMap.snd ℝ _ _) i d)
  exact fun t ht => (hg t).hasDerivWithinAt.congr_of_mem (fun _ h => heq h) ht

/-- Driving the physical reference construction with the actual common-clock cat primitive
recovers the whole original slow trajectory, including its values at every switch. -/
theorem referenceState_clockAngle_eq_catState {n : ℕ} (ω : ℝ) {ε : ℝ} (hε : 0 < ε)
    (w : Sample n) (hσ : w.2.2 ∈ unitInterval) (T : ℝ) (hT : 0 ≤ T) :
    EqOn (referenceState ω (fun t i => clockAngle (w.2.1 i) ε w.2.2 t)
      (fun i => continuous_clockAngle _ _ _) w.1 T hT) (catState ω ε w) (Icc 0 T) := by
  let θ := fun t (i : Site n) => clockAngle (w.2.1 i) ε w.2.2 t
  have hθ (i : Site n) : Continuous (fun t => θ t i) := continuous_clockAngle _ _ _
  let z := catState ω ε w
  let u := fun t => rotateState (θ t) (z t)
  let v := fun t => referenceVelocity ω (θ t) (u t)
  have hu : Continuous u := continuous_rotating θ hθ (continuous_catState_time ω hε w)
  have hv : Continuous v := continuous_velocity_along ω θ hθ hu
  have hd (s : ℝ) (hs : 0 < s) (hreg : ∀ k : ℕ, w.2.2+s/ε ≠ (k:ℝ)) :
      HasDerivAt u (v s) s := by
    have hz := catState_hasDerivAt ω hε w hσ s hs hreg
    have hq : HasDerivAt (fun t => (z t).1) (z s).2 s :=
      (ContinuousLinearMap.fst ℝ (Field n) (Field n)).hasFDerivAt.comp_hasDerivAt s hz
    have hid : (v s).1 = (z s).2 := congrArg Prod.snd (rotateState_inverse (θ s) (z s))
    apply HasDerivAt.prodMk (show HasDerivAt (fun t => (u t).1) (v s).1 s from hid ▸ hq)
    apply hasDerivAt_pi.mpr
    intro i
    exact catState_undoClockRotation_hasDerivAt ω hε w hσ i s hs hreg
  have hsmooth := remove_clock_switches hσ.1 hε hu hv hd
  have hui : u 0 = rotateState (θ 0) w.1 := congrArg (rotateState (θ 0)) (catState_zero ω ε w hσ)
  have heq := referenceCurve_unique ω θ hθ (rotateState (θ 0) w.1) T hT u hui
    (fun t ht => (hsmooth t ht.1).mono (fun _ h => h.1))
  intro t ht
  change rotateState (fun i => -θ t i) (referenceCurve ω θ hθ _ T hT t) = z t
  rw [← heq ht]
  exact rotateState_inverse (θ t) (z t)

end H2Path.Model
