import BridgeQuestionB

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace H2Path.Model.ResearchQuestion

/-- Finite-dimensional continuity in both arguments, with the original bilinear form. -/
def boundedForm {n} (B : BilinearForm n) : State n →L[ℝ] State n →L[ℝ] ℝ :=
  (IsLinearMap.mk' (fun x : State n => (B x).toContinuousLinearMap)
    (by constructor <;> intros <;> ext y <;> simp)).toContinuousLinearMap

theorem continuous_bilinear_state {n} (B : BilinearForm n) :
    Continuous (fun x : State n × State n => B x.1 x.2) :=
  ((boundedForm B).continuous.comp continuous_fst).clm_apply continuous_snd

theorem continuous_quadraticValue {n} (B : BilinearForm n) : Continuous (quadraticValue B) :=
  ((continuous_bilinear_state B).comp (continuous_id.prodMk continuous_id)).div_const 2

theorem continuous_elasticDrift {n} (ω : ℝ) : Continuous (elasticDrift (n := n) ω) := by
  unfold elasticDrift elasticForce
  fun_prop

theorem continuous_siteRotation {n} (i : Site n) : Continuous (siteRotation i) := by
  apply continuous_const.prodMk
  apply continuous_pi
  intro j
  by_cases h : j = i
  · subst j
    simp only [Pi.single_eq_same]
    apply continuous_pi
    intro d
    by_cases hd : d = 0 <;> simp [quarterTurn,hd] <;> fun_prop
  · simp only [Pi.single_eq_of_ne h]
    exact continuous_const

theorem continuous_quadraticGenerator {n} (ω : ℝ) (B : BilinearForm n) :
    Continuous (quadraticGenerator ω B) := by
  unfold quadraticGenerator
  apply Continuous.add
  · exact (continuous_bilinear_state B).comp (continuous_id.prodMk (continuous_elasticDrift ω))
  · apply continuous_const.mul
    apply continuous_finsetSum (f := fun i (z : State n) =>
      B (siteRotation i z) (siteRotation i z) + B z (siteRotation i (siteRotation i z))) Finset.univ
    intro i _
    exact (((continuous_bilinear_state B).comp
      ((continuous_siteRotation i).prodMk (continuous_siteRotation i))).add
      ((continuous_bilinear_state B).comp (continuous_id.prodMk
      ((continuous_siteRotation i).comp (continuous_siteRotation i)))))

theorem norm_le_of_energy_eq {n} {ω : ℝ} (hω : 0 < ω) (z x : State n)
    (he : totalEnergy ω x = totalEnergy ω z) :
    ‖x‖ ≤ max (Real.sqrt (2 * totalEnergy ω z) / ω) (Real.sqrt (2 * totalEnergy ω z)) := by
  let r := Real.sqrt (2 * totalEnergy ω z)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hc (i : Site n) (d : Fin 2) :
      (x.2 i d)^2 + (ω * x.1 i d)^2 ≤ 2 * totalEnergy ω z := by
    have hi : energyAt ω x i ≤ totalEnergy ω x :=
      Finset.single_le_sum (f := energyAt ω x) (fun j _ => by unfold energyAt; positivity)
        (Finset.mem_univ i)
    let g := fun d : Fin 2 => (x.2 i d)^2 + (x.1 i d - x.1 (prev i) d)^2 + ω^2*(x.1 i d)^2
    have hd : g d ≤ ∑ k, g k := Finset.single_le_sum
      (fun k _ => by dsimp [g]; positivity) (Finset.mem_univ d)
    change (∑ k, g k) / 2 ≤ _ at hi
    rw [he] at hi
    dsimp only [g] at hd
    nlinarith only [hd, hi, sq_nonneg (x.1 i d-x.1 (prev i) d)]
  change max ‖x.1‖ ‖x.2‖ ≤ max (r / ω) r
  apply max_le_max
  · apply (pi_norm_le_iff_of_nonneg (div_nonneg hr hω.le)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (div_nonneg hr hω.le)).mpr
    intro d
    rw [Real.norm_eq_abs, le_div_iff₀ hω, mul_comm, ← abs_of_pos hω, ← abs_mul]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    linarith [hc i d, sq_nonneg (x.2 i d)]
  · apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro d
    rw [Real.norm_eq_abs]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    linarith [hc i d,sq_nonneg (ω*x.1 i d)]

def drivenPath {n} (ω ε : ℝ) (z : State n) (τ : ℝ) (hτ : 0 ≤ τ)
    (s : ℝ) (b : WienerField n) :=
  referenceState ω (wienerAngle ε b) (continuous_wienerAngle ε b) z τ hτ s

theorem continuous_drivenPath {n} (ω ε : ℝ) (z : State n) {τ : ℝ} (hτ : 0 ≤ τ) :
    Continuous (fun p : WienerField n × Icc 0 τ => drivenPath ω ε z τ hτ p.2 p.1) := by
  exact continuous_referenceState_family ω (wienerAngle ε) (continuous_wienerAngle ε)
    (fun i => by unfold wienerAngle; fun_prop) (fun _ => z) continuous_const hτ

theorem bound_on_energy_level {n} {ω : ℝ} (hω : 0 < ω) (z : State n)
    {f : State n → ℝ} (hf : Continuous f) :
    ∃ C : ℝ, ∀ x, totalEnergy ω x = totalEnergy ω z → ‖f x‖ ≤ C := by
  let r := Real.sqrt (2 * totalEnergy ω z)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : State n) (max (r / ω) r)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨C,fun x he => hC x ?_⟩
  simpa only [Metric.mem_closedBall, dist_zero_right] using norm_le_of_energy_eq hω z x he

theorem continuous_drivenPath_at_time {n} (ω ε : ℝ) (z : State n) {τ : ℝ} (hτ : 0 ≤ τ)
    (s : ℝ) (hs : s ∈ Icc 0 τ) :
    Continuous (fun b => drivenPath ω ε z τ hτ s b) := by
  have h : Continuous (fun b : WienerField n => (b,(⟨s,hs⟩ : Icc 0 τ))) :=
    continuous_id.prodMk continuous_const
  have h' := (continuous_drivenPath ω ε z hτ).comp h
  simpa only [Function.comp_def] using h'

theorem reference_observable_integral {n} {ω : ℝ} (hω : 0 < ω) (ε : ℝ) (z : State n)
    {τ : ℝ} (hτ : 0 ≤ τ) {f : State n → ℝ} (hf : Continuous f) :
    (∀ s ∈ Icc 0 τ, Integrable (fun b => f (drivenPath ω ε z τ hτ s b)) (siteWienerLaw n)) ∧
    ContinuousOn (fun s => ∫ b, f (drivenPath ω ε z τ hτ s b) ∂siteWienerLaw n) (Icc 0 τ) := by
  obtain ⟨C,hC⟩ := bound_on_energy_level hω z hf
  have hm (s : ℝ) (hs : s ∈ Icc 0 τ) :
      Continuous (fun b => f (drivenPath ω ε z τ hτ s b)) :=
    hf.comp (continuous_drivenPath_at_time ω ε z hτ s hs)
  have hb (s : ℝ) (hs : s ∈ Icc 0 τ) (b : WienerField n) :
      ‖f (drivenPath ω ε z τ hτ s b)‖ ≤ C :=
    hC _ (referenceState_totalEnergy ω (wienerAngle ε b) (continuous_wienerAngle ε b) z τ hτ hs)
  constructor
  · intro s hs
    exact Integrable.of_bound (hm s hs).aestronglyMeasurable C (ae_of_all _ (hb s hs))
  · apply continuousOn_of_dominated (μ := siteWienerLaw n)
      (F := fun s b => f (drivenPath ω ε z τ hτ s b)) (bound := fun _ => C)
    · exact fun s hs => (hm s hs).aestronglyMeasurable
    · exact fun s hs => .of_forall (hb s hs)
    · exact integrable_const _
    · exact .of_forall (fun b => hf.comp_continuousOn (continuousOn_referenceState ω
        (wienerAngle ε b) (continuous_wienerAngle ε b) z τ hτ))

theorem reference_quadratic_integrable {n} {ω : ℝ} (hω : 0 < ω) (ε : ℝ) (z : State n)
    (B : BilinearForm n) {τ : ℝ} (hτ : 0 ≤ τ) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    Integrable (fun b => quadraticValue B (drivenPath ω ε z τ hτ t b)) (siteWienerLaw n) ∧
    Integrable (fun b => quadraticGenerator ω B (drivenPath ω ε z τ hτ t b)) (siteWienerLaw n) ∧
    IntegrableOn (fun s => ∫ b, quadraticGenerator ω B (drivenPath ω ε z τ hτ s b)
      ∂siteWienerLaw n) (Icc 0 t) volume := by
  have hF := reference_observable_integral hω ε z hτ (continuous_quadraticValue B)
  have hG := reference_observable_integral hω ε z hτ (continuous_quadraticGenerator ω B)
  exact ⟨hF.1 t ht,hG.1 t ht,(hG.2.mono (Icc_subset_Icc_right ht.2)).integrableOn_compact isCompact_Icc⟩

end H2Path.Model.ResearchQuestion
