import DynkinSplitConvergence

noncomputable section
open Set Filter Metric
open scoped Topology
namespace H2Path.Model.ResearchQuestion

open private grid_gauge_bound velocity_modulus gauge_cell_estimate gronwall_join rotate_dist_le
  from DynkinSplitConvergence
open private continuous_rotateState_apply from H2Analysis.ReferenceMeasurable

/-- The physical trajectory within cell k. The coefficient of the exponential
uses the left endpoint, while its physical rotation uses the observation time. -/
def splitOnCell {n} (ω : ℝ) (θ : ℝ → Site n → ℝ) (h : ℝ) (z : State n) (k : ℕ)
    (s : ℝ) : State n :=
  rotateState (fun i => -θ s i)
    (gaugeStep ω (θ (k*h)) (s-k*h) (gaugeSplit ω θ h z k))

theorem splitOnCell_continuous {n} (ω : ℝ) (θ : ℝ → Site n → ℝ)
    (hθ : ∀ i, Continuous (fun t => θ t i)) (h : ℝ) (z : State n) (k : ℕ) :
    Continuous (splitOnCell ω θ h z k) := by
  apply continuous_rotateState_apply (fun i => (hθ i).neg)
  have H : Continuous (fun u => gaugeStep ω (θ (k*h)) u (gaugeSplit ω θ h z k)) :=
    continuous_iff_continuousAt.mpr (fun u => (gaugeStep_hasDerivAt _ _ _ u).continuousAt)
  exact H.comp (continuous_id.sub continuous_const)

theorem splitOnCell_left {n} (ω : ℝ) (θ : ℝ → Site n → ℝ) (h : ℝ) (z : State n) (k : ℕ) :
    splitOnCell ω θ h z k (k*h) = referenceSplit ω θ h z k := by
  rw [splitOnCell,sub_self]
  simp only [gaugeStep,zero_smul,NormedSpace.exp_zero,one_apply_eq_self]
  rw [← reference_split_gauge_identity,rotateState_inverse]

theorem splitOnCell_right {n} (ω : ℝ) (θ : ℝ → Site n → ℝ) (h : ℝ) (z : State n) (k : ℕ) :
    splitOnCell ω θ h z k ((k+1:ℕ)*h) = referenceSplit ω θ h z (k+1) := by
  have e : ((k+1:ℕ):ℝ)*h-k*h = h := by push_cast; ring
  rw [splitOnCell,e]
  change rotateState _ (gaugeSplit ω θ h z (k+1)) = _
  rw [← reference_split_gauge_identity,rotateState_inverse]

/-- Uniform error on the entire closed portion of every mesh cell. This also
applies to a last cell truncated by the originally chosen horizon τ. -/
theorem reference_split_cell_converges {n} (ω : ℝ) (θ : ℝ → Site n → ℝ)
    (hθ : ∀ i, Continuous (fun s => θ s i)) (z : State n) (τ : ℝ) (hτ : 0 ≤ τ)
    (r : ℝ) (hr : 0 < r) :
    ∃ η > 0, ∀ h : ℝ, 0 ≤ h → h ≤ η → ∀ (k : ℕ) (s : ℝ),
      k*h ≤ s → s ≤ k*h+h → s ≤ τ →
      dist (splitOnCell ω θ h z k s) (referenceState ω θ hθ z τ hτ s) < r := by
  let K := referenceBound ω
  obtain ⟨d,hd,H⟩ := Metric.continuousAt_iff.mp
    ((gronwallBound_continuous_ε 0 K τ).continuousAt (x := 0)) (r/2) (by positivity)
  let e := d/2
  have he : 0 < e := by dsimp [e]; positivity
  have hsmall := H (show dist e (0:ℝ) < d by rw [Real.dist_eq,sub_zero,abs_of_pos he]; dsimp [e]; linarith)
  simp only [gronwallBound_ε0_δ0,Real.dist_eq,sub_zero] at hsmall
  let u := referenceCurve ω θ hθ (rotateState (θ 0) z) τ hτ
  have hu := referenceCurve_solves ω θ hθ (rotateState (θ 0) z) τ hτ
  obtain ⟨η,hη,Q⟩ := grid_gauge_bound ω θ hθ z τ hτ e he
  obtain ⟨γ,hγ,V⟩ := velocity_modulus ω θ hθ hu.continuousOn he
  refine ⟨min η γ,lt_min hη hγ,?_⟩
  intro h hh hmax k s ha hb hs
  have h0 : 0 ≤ (k:ℝ)*h := by positivity
  have hstart := Q h hh (hmax.trans (min_le_left ..)) k (ha.trans hs)
  have hc := gauge_cell_estimate ω θ h0 ha hs hu (gaugeSplit ω θ h z k) hstart
    (e := e) (fun v hv => V _ ⟨h0,ha.trans hs⟩ _ ⟨h0.trans hv.1,hv.2.le.trans hs⟩ (by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hv.1)]
      linarith [hmax.trans (min_le_right η γ), hv.2.le]))
  rw [gronwall_join,add_sub_cancel] at hc
  have hm := (gronwallBound_mono (δ := 0) (K := (K:ℝ)) le_rfl he.le K.2) hs
  apply (rotate_dist_le _ _ _).trans_lt
  have := (hc.trans hm).trans (le_abs_self _)
  linarith

end H2Path.Model.ResearchQuestion
