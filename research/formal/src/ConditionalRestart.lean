import DynkinSplit

noncomputable section
open Set
namespace H2Path.Model.ResearchQuestion

open private curve_unique_on_Icc from H2Analysis.ReferenceFlow

/-- The selected physical solution at t depends only on angles up to t, even if
the two ODE solutions were selected for different horizons. -/
theorem referenceState_causal {n : ℕ} (ω : ℝ) (θ φ : ℝ → Site n → ℝ)
    (hθ : ∀ i, Continuous (fun u => θ u i)) (hφ : ∀ i, Continuous (fun u => φ u i))
    (z : State n) {T U t : ℝ} (hT : 0 ≤ T) (hU : 0 ≤ U)
    (ht : 0 ≤ t) (htT : t ≤ T) (htU : t ≤ U) (hagree : EqOn θ φ (Icc 0 t)) :
    referenceState ω θ hθ z T hT t = referenceState ω φ hφ z U hU t := by
  let u := referenceCurve ω θ hθ (rotateState (θ 0) z) T hT
  let v := referenceCurve ω φ hφ (rotateState (φ 0) z) U hU
  have hθ0 : θ 0 = φ 0 := hagree ⟨le_rfl,ht⟩
  have h0 : u 0 = v 0 := by simp [u,v,referenceCurve_initial,hθ0]
  have hu : IsIntegralCurveOn u (fun r => referenceVelocity ω (θ r)) (Icc 0 t) :=
    (referenceCurve_solves ω θ hθ _ T hT).mono (Icc_subset_Icc_right htT)
  have hv : IsIntegralCurveOn v (fun r => referenceVelocity ω (θ r)) (Icc 0 t) := by
    intro r hr
    change HasDerivWithinAt v (referenceVelocity ω (θ r) (v r)) (Icc 0 t) r
    rw [hagree hr]
    exact ((referenceCurve_solves ω φ hφ _ U hU).mono (Icc_subset_Icc_right htU)) r hr
  have H := curve_unique_on_Icc (referenceBound ω)
    (fun r => referenceVelocity_lipschitz ω (θ r)) hu hv h0 (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)
  change rotateState (fun i => -θ t i) (u t) = rotateState (fun i => -φ t i) (v t)
  rw [H,hagree (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)]

theorem referenceState_horizon_consistent {n : ℕ} (ω : ℝ) (θ : ℝ → Site n → ℝ)
    (hθ : ∀ i, Continuous (fun u => θ u i)) (z : State n) {T U t : ℝ}
    (hT : 0 ≤ T) (hU : 0 ≤ U) (ht : 0 ≤ t) (htT : t ≤ T) (htU : t ≤ U) :
    referenceState ω θ hθ z T hT t = referenceState ω θ hθ z U hU t :=
  referenceState_causal ω θ θ hθ hθ z hT hU ht htT htU (fun _ _ => rfl)

def restartAngle {n : ℕ} (θ : ℝ → Site n → ℝ) (s u : ℝ) : Site n → ℝ :=
  θ (s+u) - θ s

theorem continuous_restartAngle {n : ℕ} (θ : ℝ → Site n → ℝ)
    (hθ : ∀ i, Continuous (fun u => θ u i)) (s : ℝ) (i : Site n) :
    Continuous (fun u => restartAngle θ s u i) :=
  ((hθ i).comp (continuous_const.add continuous_id)).sub continuous_const

private theorem rotate_zero_restart {n} (z : State n) : rotateState 0 z = z := by
  ext i d <;> fin_cases d <;> simp [rotateState,undoClockRotation]

private theorem velocity_gauge_change {n : ℕ} (ω : ℝ) (a c : Site n → ℝ) (z : State n) :
    rotateState c (referenceVelocity ω a z) = referenceVelocity ω (a+c) (rotateState c z) := by
  let x := rotateState (-a) z
  have ha : rotateState a x = z := by
    dsimp [x]
    rw [rotateState_compose,add_neg_cancel,rotate_zero_restart]
  have hac : rotateState c z = rotateState (a+c) x := by
    rw [← ha,rotateState_compose,add_comm]
  calc
    _ = rotateState c (rotateState a (elasticDrift ω x)) := by
      rw [gauge_intertwines_elastic,ha]
    _ = rotateState (a+c) (elasticDrift ω x) := by rw [rotateState_compose,add_comm]
    _ = _ := by rw [gauge_intertwines_elastic,← hac]

/-- Restart the actual physical flow at s throughout any remaining finite
interval. The new driver consists of increments relative to the angle at s.
No restriction on the original initial angle is needed. -/
theorem referenceState_restart_on {n : ℕ} (ω : ℝ) (θ : ℝ → Site n → ℝ)
    (hθ : ∀ i, Continuous (fun u => θ u i)) (z : State n)
    {τ s T : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) (hT : 0 ≤ T) (hfinish : s+T ≤ τ) :
    EqOn (fun u => referenceState ω θ hθ z τ hτ (s+u))
      (referenceState ω (restartAngle θ s) (continuous_restartAngle θ hθ s)
        (referenceState ω θ hθ z τ hτ s) T hT) (Icc 0 T) := by
  let u := referenceCurve ω θ hθ (rotateState (θ 0) z) τ hτ
  let v := fun r => rotateState (-(θ s)) (u (s+r))
  let φ := restartAngle θ s
  let z' := referenceState ω θ hθ z τ hτ s
  have h0 : v 0 = rotateState (φ 0) z' := by
    simp only [v,φ,restartAngle,add_zero,sub_self,rotate_zero_restart]
    rfl
  have hsmap : MapsTo (fun r : ℝ => s+r) (Icc 0 T) (Icc 0 τ) := by
    intro r hr
    exact ⟨add_nonneg hs hr.1,(add_le_add_right hr.2 s).trans hfinish⟩
  have hv : IsIntegralCurveOn v (fun r => referenceVelocity ω (φ r)) (Icc 0 T) := by
    intro r hr
    have htime : HasDerivWithinAt (fun y : ℝ => s+y) 1 (Icc 0 T) r :=
      ((hasDerivAt_id r).const_add s).hasDerivWithinAt
    have hu := referenceCurve_solves ω θ hθ (rotateState (θ 0) z) τ hτ (s+r) (hsmap hr)
    have hdr : HasDerivWithinAt (fun y => u (s+y)) (referenceVelocity ω (θ (s+r)) (u (s+r)))
        (Icc 0 T) r := by simpa [Function.comp_def,u] using hu.scomp r htime hsmap
    have H := (rotationOperator (-(θ s))).hasFDerivAt.comp_hasDerivWithinAt r hdr
    change HasDerivWithinAt v (rotateState (-(θ s)) (referenceVelocity ω (θ (s+r)) (u (s+r))))
      (Icc 0 T) r at H
    simpa only [velocity_gauge_change,φ,restartAngle,sub_eq_add_neg,v] using H
  have eq := referenceCurve_unique ω φ (continuous_restartAngle θ hθ s) (rotateState (φ 0) z')
    T hT v h0 hv
  intro r hr
  change rotateState (-(θ (s+r))) (u (s+r)) = rotateState (-(φ r)) _
  rw [← eq hr]
  change _ = rotateState (-(φ r)) (rotateState (-(θ s)) (u (s+r)))
  rw [rotateState_compose,show -(φ r) + -(θ s) = -(θ (s+r)) by dsimp [φ,restartAngle]; abel]

theorem referenceState_restart {n : ℕ} (ω : ℝ) (θ : ℝ → Site n → ℝ)
    (hθ : ∀ i, Continuous (fun u => θ u i)) (z : State n)
    {τ s t : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t ≤ τ) :
    referenceState ω θ hθ z τ hτ (s+t) =
      referenceState ω (restartAngle θ s) (continuous_restartAngle θ hθ s)
        (referenceState ω θ hθ z τ hτ s) t ht t :=
  referenceState_restart_on ω θ hθ z hτ hs ht hst (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)

end H2Path.Model.ResearchQuestion
