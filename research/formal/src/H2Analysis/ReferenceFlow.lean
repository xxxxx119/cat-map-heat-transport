import H2Analysis.GaugePath
import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.ODE.ExistUnique

noncomputable section
open Filter Set Metric
open scoped NNReal Topology

namespace H2Path.Model

section Continuation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem join_curves {F : ℝ → E → E} {u v : ℝ → E} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hu : IsIntegralCurveOn u F (Icc 0 a))
    (hv : IsIntegralCurveOn v F (Icc a b)) (he : v a = u a) :
    ∃ w : ℝ → E, w 0 = u 0 ∧ IsIntegralCurveOn w F (Icc 0 b) := by
  let w (t : ℝ) := if t ≤ a then u t else v t
  have hwu : EqOn w u (Icc 0 a) := fun t ht => ite_eq_left ht.2
  have hwv : EqOn w v (Icc a b) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | h
    · simp [w, he]
    · simp [w, not_le.mpr h]
  have hu' : IsIntegralCurveOn w F (Icc 0 a) := by
    intro t ht
    rw [hwu ht]
    exact (hu t ht).congr_of_mem (fun _ h => hwu h) ht
  have hv' : IsIntegralCurveOn w F (Icc a b) := by
    intro t ht
    rw [hwv ht]
    exact (hv t ht).congr_of_mem (fun _ h => hwv h) ht
  refine ⟨w, ite_eq_left ha, ?_⟩
  intro t ht
  rcases lt_trichotomy t a with h | rfl | h
  · apply (hu' t ⟨ht.1,h.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with s hs hs'
    exact ⟨hs.1,le_of_lt hs'⟩
  · rw [← Icc_union_Icc_eq_Icc ha hab]
    exact (hu' _ ⟨ha,le_rfl⟩).union (hv' _ ⟨le_rfl,hab⟩)
  · apply (hv' t ⟨h.le,ht.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with s hs hs'
    exact ⟨le_of_lt hs',hs.2⟩

private theorem exists_curve_on_Icc {F : ℝ → E → E} (K : ℝ≥0)
    (hl : ∀ t, LipschitzWith K (F t)) (hz : ∀ t, F t 0 = 0)
    (hc : ∀ z, Continuous (fun t => F t z)) (T : ℝ) (z : E) :
    ∃ u : ℝ → E, u 0 = z ∧ IsIntegralCurveOn u F (Icc 0 T) := by
  let δ : ℝ := (2 * ((K : ℝ)+1))⁻¹
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hKδ : (2 * (K : ℝ)) * δ ≤ 1 := by
    dsimp [δ]
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  have step (a : ℝ) (y : E) :
      ∃ u : ℝ → E, u a = y ∧ IsIntegralCurveOn u F (Icc a (a+δ)) := by
    let radius : ℝ≥0 := ‖y‖₊ + 1
    let bound : ℝ≥0 := 2*K*radius
    let t₀ : Icc a (a+δ) := ⟨a,le_rfl,by linarith⟩
    have hpl : IsPicardLindelof F t₀ y radius 0 bound K := by
      refine ⟨fun t _ => (hl t).lipschitzOnWith, fun x _ => (hc x).continuousOn, ?_, ?_⟩
      · intro t _ x hx
        have hnorm := (hl t).dist_le_mul x 0
        rw [hz, dist_zero_right, dist_zero_right] at hnorm
        have hdist := mem_closedBall_iff_norm.mp hx
        have htri : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by simpa using norm_add_le (x-y) y
        change ‖F t x‖ ≤ 2 * (K : ℝ) * (‖y‖+1)
        change ‖x-y‖ ≤ ‖y‖+1 at hdist
        nlinarith [mul_nonneg (show 0 ≤ (K:ℝ) from K.2)
          (show 0 ≤ 2*(‖y‖+1)-‖x‖ by linarith)]
      · change (bound : ℝ) * max (a+δ-a) (a-a) ≤ (radius : ℝ) - 0
        rw [add_sub_cancel_left, sub_self, max_eq_left hd.le, sub_zero]
        change (2 * (K : ℝ) * (radius : ℝ)) * δ ≤ (radius : ℝ)
        nlinarith [mul_nonneg (show 0 ≤ (radius:ℝ) from radius.2) (sub_nonneg.mpr hKδ)]
    exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have extend (k : ℕ) : ∃ u : ℝ → E, u 0 = z ∧ IsIntegralCurveOn u F (Icc 0 (k*δ)) := by
    induction k with
    | zero =>
      obtain ⟨u,hi,hu⟩ := step 0 z
      refine ⟨u, hi, hu.mono (Icc_subset_Icc_right ?_)⟩
      simpa using hd.le
    | succ k ih =>
      obtain ⟨u,hui,hu⟩ := ih
      obtain ⟨v,hvi,hv⟩ := step ((k:ℝ)*δ) (u (k*δ))
      obtain ⟨w,hwi,hw⟩ := join_curves (a := (k:ℝ)*δ) (b := (k:ℝ)*δ + δ)
        (by positivity) (by linarith) hu hv hvi
      exact ⟨w, hwi.trans hui, by simpa [Nat.cast_succ,add_mul] using hw⟩
  obtain ⟨k,hk⟩ := exists_nat_ge (T/δ)
  have hbound : T ≤ (k:ℝ)*δ := (div_le_iff₀ hd).mp hk
  obtain ⟨u,hu,hd'⟩ := extend k
  exact ⟨u, hu, hd'.mono (Icc_subset_Icc_right hbound)⟩

omit [CompleteSpace E] in
private theorem curve_unique_on_Icc {F : ℝ → E → E} (K : ℝ≥0)
    (hl : ∀ t, LipschitzWith K (F t)) {T : ℝ} {u v : ℝ → E}
    (hu : IsIntegralCurveOn u F (Icc 0 T)) (hv : IsIntegralCurveOn v F (Icc 0 T))
    (he : u 0 = v 0) : EqOn u v (Icc 0 T) := by
  have right {g : ℝ → E} (hg : IsIntegralCurveOn g F (Icc 0 T)) (t : ℝ) (ht : t ∈ Ico 0 T) :
      HasDerivWithinAt g (F t (g t)) (Ici t) t := by
    apply (hg t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
    exact Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
  exact ODE_solution_unique_of_mem_Icc_right (fun t _ => (hl t).lipschitzOnWith (s := univ))
    hu.continuousOn (right hu) (fun _ _ => mem_univ _) hv.continuousOn (right hv)
    (fun _ _ => mem_univ _) he

end Continuation

/-- The original elastic drift after removing the momentum rotations. The forward
rotation is the inverse of the rotation used to remove the fast force. -/
def referenceVelocity {n : ℕ} (ω : ℝ) (θ : Site n → ℝ) (u : State n) : State n :=
  (fun i => undoClockRotation (-θ i) (u.2 i),
   fun i => undoClockRotation (θ i) (elasticForce ω u.1 i))

private theorem rotation_norm_le (θ : ℝ) (p : Plane) : ‖undoClockRotation θ p‖ ≤ 2*‖p‖ := by
  have hp (d : Fin 2) : |p d| ≤ ‖p‖ := norm_le_pi_norm p d
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro d
  change |undoClockRotation θ p d| ≤ _
  have hc (d : Fin 2) : |Real.cos θ * p d| ≤ ‖p‖ := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (abs_nonneg _)).trans (by simpa using hp d)
  have hs (d : Fin 2) : |Real.sin θ * p d| ≤ ‖p‖ := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (abs_nonneg _)).trans (by simpa using hp d)
  by_cases hd : d = 0
  · simpa [undoClockRotation, hd, two_mul] using (abs_sub _ _).trans (add_le_add (hc 0) (hs 1))
  · simpa [undoClockRotation, hd, two_mul] using (abs_add_le _ _).trans (add_le_add (hs 0) (hc 1))

private theorem force_norm_le {n : ℕ} (ω : ℝ) (q : Field n) (i : Site n) :
    ‖elasticForce ω q i‖ ≤ (4 + ω^2)*‖q‖ := by
  have he : elasticForce ω q i = q (next i) + q (prev i) - (2+ω^2) • q i := rfl
  rw [he]
  have h1 := norm_le_pi_norm q (next i)
  have h2 := norm_le_pi_norm q (prev i)
  have h3 := mul_le_mul_of_nonneg_left (norm_le_pi_norm q i) (show 0 ≤ 2+ω^2 by positivity)
  calc
    _ ≤ ‖q (next i) + q (prev i)‖ + ‖(2+ω^2) • q i‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 2+ω^2 by positivity)]
      linarith [norm_add_le (q (next i)) (q (prev i))]

def referenceBound (ω : ℝ) : ℝ≥0 := ⟨2*(4+ω^2), by positivity⟩

theorem referenceVelocity_lipschitz {n : ℕ} (ω : ℝ) (θ : Site n → ℝ) :
    LipschitzWith (referenceBound ω) (referenceVelocity ω θ) := by
  have hsub (x y : State n) :
      referenceVelocity ω θ x - referenceVelocity ω θ y = referenceVelocity ω θ (x-y) := by
    ext i d <;> by_cases hd : d = 0 <;>
      simp [referenceVelocity, undoClockRotation, elasticForce, hd] <;> ring
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm, hsub]
  let z := x-y
  change max ‖(referenceVelocity ω θ z).1‖ ‖(referenceVelocity ω θ z).2‖ ≤ (2*(4+ω^2))*‖z‖
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply (rotation_norm_le _ _).trans
    have hp := (norm_le_pi_norm z.2 i).trans (norm_snd_le z)
    nlinarith [mul_nonneg (sq_nonneg ω) (norm_nonneg z), norm_nonneg z]
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply (rotation_norm_le _ _).trans
    have hforce := (force_norm_le ω z.1 i).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le z) (show 0 ≤ 4+ω^2 by positivity))
    linarith

private theorem referenceVelocity_continuous {n : ℕ} (ω : ℝ) {θ : ℝ → Site n → ℝ}
    (hθ : ∀ i, Continuous (fun t => θ t i)) (z : State n) :
    Continuous (fun t => referenceVelocity ω (θ t) z) := by
  apply Continuous.prodMk
  all_goals
    apply continuous_pi
    intro i
    apply continuous_pi
    intro d
    by_cases hd : d = 0 <;> simp [undoClockRotation, hd] <;> fun_prop

/-- Existence and uniqueness, up to equality on the given physical time interval,
of the gauged reference ODE for any continuous family of site angles. -/
theorem exists_unique_referenceCurve {n : ℕ} (ω : ℝ) {θ : ℝ → Site n → ℝ}
    (hθ : ∀ i, Continuous (fun t => θ t i)) (z : State n) {T : ℝ} (_hT : 0 ≤ T) :
    ∃ u : ℝ → State n, u 0 = z ∧ IsIntegralCurveOn u
      (fun t => referenceVelocity ω (θ t)) (Icc 0 T) ∧
      ∀ v : ℝ → State n, v 0 = z → IsIntegralCurveOn v (fun t => referenceVelocity ω (θ t)) (Icc 0 T) →
        EqOn v u (Icc 0 T) := by
  have hz (t : ℝ) : referenceVelocity ω (θ t) (0 : State n) = 0 := by
    ext i d <;> by_cases hd : d = 0 <;> simp [referenceVelocity, undoClockRotation, elasticForce, hd]
  obtain ⟨u,hi,hu⟩ := exists_curve_on_Icc (referenceBound ω)
    (fun t => referenceVelocity_lipschitz ω (θ t)) hz (referenceVelocity_continuous ω hθ) T z
  exact ⟨u, hi, hu, fun v hv₀ hv => curve_unique_on_Icc (referenceBound ω)
    (fun t => referenceVelocity_lipschitz ω (θ t)) hv hu (hv₀.trans hi.symm)⟩

/-- Solution in the gauged variables at a prescribed horizon. -/
def referenceCurve {n : ℕ} (ω : ℝ) (θ : ℝ → Site n → ℝ)
    (hθ : ∀ i, Continuous (fun t => θ t i)) (z : State n) (T : ℝ) (hT : 0 ≤ T) :
    ℝ → State n := (exists_unique_referenceCurve ω hθ z hT).choose

theorem referenceCurve_initial {n : ℕ} (ω : ℝ) (θ : ℝ → Site n → ℝ)
    (hθ : ∀ i, Continuous (fun t => θ t i)) (z : State n) (T : ℝ) (hT : 0 ≤ T) :
    referenceCurve ω θ hθ z T hT 0 = z :=
  (exists_unique_referenceCurve ω hθ z hT).choose_spec.1

theorem referenceCurve_solves {n : ℕ} (ω : ℝ) (θ : ℝ → Site n → ℝ)
    (hθ : ∀ i, Continuous (fun t => θ t i)) (z : State n) (T : ℝ) (hT : 0 ≤ T) :
    IsIntegralCurveOn (referenceCurve ω θ hθ z T hT) (fun t => referenceVelocity ω (θ t)) (Icc 0 T) :=
  (exists_unique_referenceCurve ω hθ z hT).choose_spec.2.1

theorem referenceCurve_unique {n : ℕ} (ω : ℝ) (θ : ℝ → Site n → ℝ)
    (hθ : ∀ i, Continuous (fun t => θ t i)) (z : State n) (T : ℝ) (hT : 0 ≤ T) (v : ℝ → State n)
    (h0 : v 0 = z) (hv : IsIntegralCurveOn v (fun t => referenceVelocity ω (θ t)) (Icc 0 T)) :
    EqOn v (referenceCurve ω θ hθ z T hT) (Icc 0 T) :=
  (exists_unique_referenceCurve ω hθ z hT).choose_spec.2.2 v h0 hv

def rotateState {n : ℕ} (θ : Site n → ℝ) (z : State n) : State n :=
  (z.1, fun i => undoClockRotation (θ i) (z.2 i))

theorem rotateState_inverse {n : ℕ} (θ : Site n → ℝ) (z : State n) :
    rotateState (fun i => -θ i) (rotateState θ z) = z := by
  refine Prod.ext ?_ ?_
  · rfl
  · funext i d
    fin_cases d
    · simp [rotateState, undoClockRotation]
      linear_combination (norm := ring) (z.2 i 0) * Real.sin_sq_add_cos_sq (θ i)
    · simp [rotateState, undoClockRotation]
      linear_combination (norm := ring) (z.2 i 1) * Real.sin_sq_add_cos_sq (θ i)

/-- Physical reference state obtained by rotating the initial condition into the gauge,
evolving the continuous-coefficient ODE, and rotating the momentum back. -/
def referenceState {n : ℕ} (ω : ℝ) (θ : ℝ → Site n → ℝ)
    (hθ : ∀ i, Continuous (fun t => θ t i)) (z : State n) (T : ℝ) (hT : 0 ≤ T) (s : ℝ) : State n :=
  rotateState (fun i => -θ s i) (referenceCurve ω θ hθ (rotateState (θ 0) z) T hT s)

theorem referenceState_initial {n : ℕ} (ω : ℝ) (θ : ℝ → Site n → ℝ)
    (hθ : ∀ i, Continuous (fun t => θ t i)) (z : State n) (T : ℝ) (hT : 0 ≤ T) :
    referenceState ω θ hθ z T hT 0 = z := by
  rw [referenceState, referenceCurve_initial, rotateState_inverse]

theorem continuousOn_referenceState {n : ℕ} (ω : ℝ) (θ : ℝ → Site n → ℝ)
    (hθ : ∀ i, Continuous (fun t => θ t i)) (z : State n) (T : ℝ) (hT : 0 ≤ T) :
    ContinuousOn (referenceState ω θ hθ z T hT) (Icc 0 T) := by
  let u := referenceCurve ω θ hθ (rotateState (θ 0) z) T hT
  have hu : ContinuousOn u (Icc 0 T) := (referenceCurve_solves ω θ hθ _ T hT).continuousOn
  have hp (i : Site n) (d : Fin 2) : ContinuousOn (fun t => (u t).2 i d) (Icc 0 T) :=
    (continuous_apply d).comp_continuousOn ((continuous_apply i).comp_continuousOn hu.snd)
  refine hu.fst.prodMk (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun d => ?_)
  change ContinuousOn (fun t => undoClockRotation (-θ t i) ((u t).2 i) d) _
  by_cases hd : d = 0 <;> simp only [undoClockRotation, hd, ite_true, ite_false] <;> fun_prop

end H2Path.Model
