import DynkinSplit

noncomputable section
open Set Filter Metric
open scoped Topology NNReal

namespace H2Path.Model.ResearchQuestion

open private continuous_referenceVelocity_apply from H2Analysis.ReferenceMeasurable

private theorem gronwall_join (δ K e x y : ℝ) :
    gronwallBound (gronwallBound δ K e x) K e y = gronwallBound δ K e (x+y) := by
  by_cases hc : K = 0
  · simp [gronwallBound,hc]; ring
  · simp only [gronwallBound_of_K_ne_0 hc,mul_add,Real.exp_add]
    ring

/-- Grönwall comparison on one mesh interval. Only the true curve is tested
against the frozen vector field, so no smoothness of a step driver is needed. -/
private theorem gauge_cell_estimate {n : ℕ} (ω : ℝ) (θ : ℝ → Site n → ℝ)
    {u : ℝ → State n} {τ a b e d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ τ)
    (hu : IsIntegralCurveOn u (fun s => referenceVelocity ω (θ s)) (Icc 0 τ))
    (v : State n) (hd : dist v (u a) ≤ d)
    (he : ∀ s ∈ Ico a b, dist (referenceVelocity ω (θ s) (u s))
      (referenceVelocity ω (θ a) (u s)) ≤ e) :
    dist (gaugeStep ω (θ a) (b-a) v) (u b) ≤ gronwallBound d (referenceBound ω) e (b-a) := by
  let f := fun t : ℝ => gaugeStep ω (θ a) (t-a) v
  have hf (s : ℝ) : HasDerivAt f (referenceVelocity ω (θ a) (f s)) s := by
    simpa [f, Function.comp_def] using (gaugeStep_hasDerivAt ω (θ a) v (s-a)).scomp s
      ((hasDerivAt_id s).sub_const a)
  have hu' (s : ℝ) (hs : s ∈ Ico a b) :
      HasDerivWithinAt u (referenceVelocity ω (θ s) (u s)) (Ici s) s := by
    apply (hu s ⟨ha.trans hs.1,hs.2.le.trans hb⟩).mono_of_mem_nhdsWithin
    exact Filter.mem_of_superset (Icc_mem_nhdsGE (hs.2.trans_le hb)) (Icc_subset_Icc_left (ha.trans hs.1))
  have h0 : f a = v := by simp [f,gaugeStep]
  have H := dist_le_of_approx_trajectories_ODE (v := fun _ : ℝ => referenceVelocity ω (θ a))
    (fun _ => referenceVelocity_lipschitz ω (θ a))
    (continuous_iff_continuousAt.mpr (fun s => (hf s).continuousAt)).continuousOn
    (fun s _ => (hf s).hasDerivWithinAt) (fun s _ => (dist_self _).le)
    (hu.continuousOn.mono (Icc_subset_Icc ha hb)) hu' he (h0 ▸ hd : dist (f a) (u a) ≤ d)
    b ⟨hab,le_rfl⟩
  simpa only [zero_add] using H

private theorem velocity_modulus {n : ℕ} (ω : ℝ) (θ : ℝ → Site n → ℝ)
    (hθ : ∀ i, Continuous (fun s => θ s i)) {τ : ℝ} {u : ℝ → State n}
    (hu : ContinuousOn u (Icc 0 τ)) {e : ℝ} (he : 0 < e) :
    ∃ η > 0, ∀ a ∈ Icc 0 τ, ∀ s ∈ Icc 0 τ, dist s a ≤ η →
    dist (referenceVelocity ω (θ s) (u s)) (referenceVelocity ω (θ a) (u s)) ≤ e := by
  let I := Icc (0:ℝ) τ
  let G := fun p : I × I => referenceVelocity ω (θ p.1) (u p.2)
  have hc : Continuous G := by
    have hv : Continuous (fun p : I × I => u p.2) := hu.domRestrict.comp continuous_snd
    have hθ' (i : Site n) : Continuous (fun p : I × I => θ p.1 i) :=
      (hθ i).comp (continuous_subtype_val.comp continuous_fst)
    exact continuous_referenceVelocity_apply ω hθ' hv
  obtain ⟨η,hη,h⟩ := Metric.uniformContinuous_iff_le.mp (CompactSpace.uniformContinuous_of_continuous hc) e he
  refine ⟨η,hη,?_⟩
  intro a ha s hs hsa
  apply h (a := (⟨s,hs⟩,⟨s,hs⟩)) (b := (⟨a,ha⟩,⟨s,hs⟩))
  change max (dist s a) (dist s s) ≤ η
  simpa using hsa

private theorem grid_gauge_bound {n : ℕ} (ω : ℝ) (θ : ℝ → Site n → ℝ)
    (hθ : ∀ i, Continuous (fun t => θ t i)) (z : State n) (τ : ℝ) (hτ : 0 ≤ τ)
    (e : ℝ) (he : 0 < e) :
    ∃ η > 0, ∀ h : ℝ, 0 ≤ h → h ≤ η → ∀ k : ℕ, k*h ≤ τ →
    dist (gaugeSplit ω θ h z k) (referenceCurve ω θ hθ (rotateState (θ 0) z) τ hτ (k*h))
      ≤ gronwallBound 0 (referenceBound ω) e (k*h) := by
  let u := referenceCurve ω θ hθ (rotateState (θ 0) z) τ hτ
  have hu := referenceCurve_solves ω θ hθ (rotateState (θ 0) z) τ hτ
  obtain ⟨η,hη,hmod⟩ := velocity_modulus ω θ hθ hu.continuousOn he
  refine ⟨η,hη,?_⟩
  intro h hh hhη k
  induction k with
  | zero => simp [gaugeSplit,referenceCurve_initial,gronwallBound_x0]
  | succ k ih =>
    intro hend
    have hk : (k : ℝ)*h ≤ (k+1 : ℕ)*h := by exact_mod_cast mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ (k+1:ℕ) by simp) hh
    have hstart : 0 ≤ (k : ℝ)*h := by positivity
    have hdiff : ((k+1 : ℕ):ℝ)*h - k*h = h := by push_cast; ring
    have HB := gauge_cell_estimate ω θ hstart hk hend (u := u) hu (gaugeSplit ω θ h z k)
      (ih (hk.trans hend)) (e := e) (fun s hs => hmod _ ⟨hstart,hk.trans hend⟩ _
        ⟨hstart.trans hs.1,hs.2.le.trans hend⟩ (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2.le]))
    rw [hdiff,gronwall_join] at HB
    simpa only [gaugeSplit,Nat.cast_succ,add_mul,one_mul] using HB

private theorem rotate_dist_le {n : ℕ} (a : Site n → ℝ) (x y : State n) :
    dist (rotateState a x) (rotateState a y) ≤ 2 * dist x y := by
  have hrot (v : State n) : ‖rotateState a v‖ ≤ 2 * ‖v‖ := by
    change max ‖v.1‖ ‖(rotateState a v).2‖ ≤ _
    apply max_le
    · linarith [norm_fst_le v, norm_nonneg v]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro d
    have hp (j : Fin 2) : |v.2 i j| ≤ ‖v‖ :=
      (norm_le_pi_norm (v.2 i) j).trans ((norm_le_pi_norm v.2 i).trans (norm_snd_le v))
    have hc (j : Fin 2) : |Real.cos (a i)*v.2 i j| ≤ ‖v‖ := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)).trans (by simpa using hp j)
    have hs (j : Fin 2) : |Real.sin (a i)*v.2 i j| ≤ ‖v‖ := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)).trans (by simpa using hp j)
    fin_cases d
    · simpa [rotateState,undoClockRotation,two_mul] using (abs_sub _ _).trans (add_le_add (hc 0) (hs 1))
    · simpa [rotateState,undoClockRotation,two_mul] using (abs_add_le _ _).trans (add_le_add (hs 0) (hc 1))
  rw [dist_eq_norm,dist_eq_norm]
  change ‖rotationOperator a x - rotationOperator a y‖ ≤ _
  rw [← map_sub]
  exact hrot _

/-- Uniformly over every mesh point within the original horizon, without any
condition on the initial continuous angle. -/
theorem reference_split_converges {n : ℕ} (ω : ℝ) (θ : ℝ → Site n → ℝ)
    (hθ : ∀ i, Continuous (fun t => θ t i)) (z : State n) (τ : ℝ) (hτ : 0 ≤ τ)
    (r : ℝ) (hr : 0 < r) :
    ∃ η > 0, ∀ h : ℝ, 0 ≤ h → h ≤ η → ∀ k : ℕ, k*h ≤ τ →
    dist (referenceSplit ω θ h z k) (referenceState ω θ hθ z τ hτ (k*h)) < r := by
  let K := referenceBound ω
  obtain ⟨d,hd,hd'⟩ := Metric.continuousAt_iff.mp
    ((gronwallBound_continuous_ε 0 K τ).continuousAt (x := 0)) (r/2) (by positivity)
  have hde : dist (d/2) (0:ℝ) < d := by rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)]; linarith
  have hsmall := hd' hde
  simp only [gronwallBound_ε0_δ0, Real.dist_eq, sub_zero] at hsmall
  obtain ⟨η,hη,H⟩ := grid_gauge_bound ω θ hθ z τ hτ (d/2) (by positivity)
  refine ⟨η,hη,?_⟩
  intro h hh hhη k hk
  have hsub := H h hh hhη k hk
  have hmono := (gronwallBound_mono (δ := 0) (K := (K:ℝ)) le_rfl (show 0 ≤ d/2 by positivity) K.2) hk
  have hid := congrArg (rotateState (fun i => -θ (k*h) i)) (reference_split_gauge_identity ω θ h z k)
  rw [rotateState_inverse] at hid
  rw [hid,referenceState]
  exact (rotate_dist_le _ _ _).trans_lt (by
    have hd := (hsub.trans hmono).trans (le_abs_self _)
    linarith)

end H2Path.Model.ResearchQuestion
