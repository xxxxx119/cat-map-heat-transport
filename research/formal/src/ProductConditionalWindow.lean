import ConditionalSlowQuadraticDynkin

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace H2Path.Model.ResearchQuestion

def pathWindowIntegral {n} (ω ε : ℝ) (z : State n) (G : State n → ℝ) (τ : ℝ) (hτ : 0 ≤ τ)
    (s t : ℝ) (b : WienerField n) := ∫ r in Icc s t, G (drivenPath ω ε z τ hτ r b)

attribute [local instance] Measure.Subtype.measureSpace

private local instance finiteTimeVolume (s t : ℝ) : IsFiniteMeasure (volume : Measure (Icc s t)) := by
  constructor
  change (Measure.comap Subtype.val (volume : Measure ℝ)) (univ : Set (Icc s t)) < ⊤
  rw [comap_subtype_coe_apply measurableSet_Icc, image_univ, Subtype.range_coe_subtype]
  exact isCompact_Icc.measure_lt_top

private theorem continuous_joint_window_path {n} (ω ε : ℝ) {τ s t : ℝ} (hτ : 0 ≤ τ)
    (hs : 0 ≤ s) (ht : t ≤ τ) :
    Continuous (fun p : (State n × WienerField n) × Icc s t => drivenPath ω ε p.1.1 τ hτ p.2 p.1.2) := by
  have ha (i : Site n) : Continuous (fun p : (State n × WienerField n) × ℝ =>
      wienerAngle ε p.1.2 p.2 i) := by unfold wienerAngle; fun_prop
  have H := continuous_referenceState_family ω (fun p : State n × WienerField n => wienerAngle ε p.2)
    (fun p => continuous_wienerAngle ε p.2) ha Prod.fst continuous_fst hτ
  let inc (r : Icc s t) : Icc 0 τ := ⟨r, hs.trans r.2.1,r.2.2.trans ht⟩
  have hc : Continuous inc := continuous_subtype_val.subtype_mk _
  exact H.comp (continuous_fst.prodMk (hc.comp continuous_snd))

theorem measurable_pathWindowIntegral_joint {n} (ω ε : ℝ) {G : State n → ℝ} (hG : Continuous G)
    {τ s t : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) (ht : t ≤ τ) :
    Measurable (fun p : State n × WienerField n => pathWindowIntegral ω ε p.1 G τ hτ s t p.2) := by
  let f (p : State n × WienerField n) (r : Icc s t) := G (drivenPath ω ε p.1 τ hτ r p.2)
  have hc : Continuous (Function.uncurry f) := hG.comp (continuous_joint_window_path ω ε hτ hs ht)
  convert (hc.stronglyMeasurable.integral_prod_right (ν := volume)).measurable using 1
  funext p
  exact (integral_subtype measurableSet_Icc _).symm

theorem pathWindowIntegral_norm_bound {n} (ω ε : ℝ) (z : State n) (G : State n → ℝ)
    {τ s t : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) (ht : t ≤ τ) (b : WienerField n) {C : ℝ}
    (hC : ∀ x, totalEnergy ω x = totalEnergy ω z → ‖G x‖ ≤ C) :
    ‖pathWindowIntegral ω ε z G τ hτ s t b‖ ≤ C * volume.real (Icc s t) := by
  apply norm_setIntegral_le_of_norm_le_const_ae' isCompact_Icc.measure_lt_top
  exact ae_of_all _ fun r hr => hC _ (referenceState_totalEnergy _ _ _ _ _ hτ
    ⟨hs.trans hr.1,hr.2.trans ht⟩)

theorem integrable_pathWindowIntegral {n} {ω : ℝ} (hω : 0 < ω) (ε : ℝ) (z : State n)
    {G : State n → ℝ} (hG : Continuous G) {τ s t : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) (ht : t ≤ τ) :
    Integrable (pathWindowIntegral ω ε z G τ hτ s t) (siteWienerLaw n) := by
  obtain ⟨C,hC⟩ := bound_on_energy_level hω z hG
  have hm := (measurable_pathWindowIntegral_joint ω ε hG hτ hs ht).comp
    (measurable_const (a:=z) |>.prodMk measurable_id)
  exact Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all _ fun b =>
    pathWindowIntegral_norm_bound ω ε z G hτ hs ht b hC)

theorem continuousObservable_shell_bound {n} {ω : ℝ} (hω : 0 < ω) {G : State n → ℝ} (hG : Continuous G) :
    ∃ C : ℝ, ∀ x, totalEnergy ω x = size n → ‖G x‖ ≤ C := by
  let r := Real.sqrt (2*size n)
  obtain ⟨C,H⟩ := (isCompact_closedBall (0 : State n) (max (r/ω) r)).exists_bound_of_continuousOn hG.continuousOn
  refine ⟨C,fun x hx => H x ?_⟩
  simpa [Metric.mem_closedBall,r,hx] using norm_le_of_energy_eq hω x x rfl

theorem integrable_slow_pathWindowIntegral {n} {ω : ℝ} (hω : 0 < ω)
    {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (ε : ℝ)
    {G : State n → ℝ} (hG : Continuous G) {τ s t : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) (ht : t ≤ τ) :
    Integrable (fun p : State n × WienerField n => pathWindowIntegral ω ε p.1 G τ hτ s t p.2)
      ((slowLaw laws n).prod (siteWienerLaw n)) := by
  obtain ⟨C,hC⟩ := continuousObservable_shell_bound hω hG
  apply Integrable.of_bound (measurable_pathWindowIntegral_joint ω ε hG hτ hs ht).aestronglyMeasurable
    (C * volume.real (Icc s t))
  filter_upwards [slowWienerLaw_ae_energy hl n] with p hp
  exact pathWindowIntegral_norm_bound ω ε p.1 G hτ hs ht p.2 (fun x hx => hC x (hx.trans hp))

theorem integrable_slow_stateObservable {n} {ω : ℝ} (hω : 0 < ω)
    {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (ε : ℝ)
    {G : State n → ℝ} (hG : Continuous G) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : t ∈ Icc 0 τ) :
    Integrable (fun p : State n × WienerField n => G (drivenPath ω ε p.1 τ hτ t p.2))
      ((slowLaw laws n).prod (siteWienerLaw n)) := by
  obtain ⟨C,hC⟩ := continuousObservable_shell_bound hω hG
  apply Integrable.of_bound (hG.comp (continuous_drivenPath_joint_at_time ω ε hτ t ht)).aestronglyMeasurable C
  filter_upwards [slowWienerLaw_ae_energy hl n] with p hp
  exact hC _ ((referenceState_totalEnergy _ _ _ _ _ hτ ht).trans hp)

theorem integral_pathWindowIntegral {n} {ω : ℝ} (hω : 0 < ω) (ε : ℝ) (z : State n)
    {G : State n → ℝ} (hG : Continuous G) {τ s t : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) (ht : t ≤ τ) :
    (∫ b, pathWindowIntegral ω ε z G τ hτ s t b ∂siteWienerLaw n) =
      ∫ r in Icc s t, ∫ b, G (drivenPath ω ε z τ hτ r b) ∂siteWienerLaw n := by
  let f (b : WienerField n) (r : Icc s t) := G (drivenPath ω ε z τ hτ r b)
  obtain ⟨C,hC⟩ := bound_on_energy_level hω z hG
  have hc : Continuous (Function.uncurry f) := hG.comp ((continuous_joint_window_path ω ε hτ hs ht).comp
    ((continuous_const (y:=z) |>.prodMk continuous_fst).prodMk continuous_snd))
  have hi : Integrable (Function.uncurry f) ((siteWienerLaw n).prod volume) := by
    apply Integrable.of_bound hc.aestronglyMeasurable C
    exact ae_of_all _ fun ⟨b,r⟩ => hC _ (referenceState_totalEnergy _ _ _ _ _ hτ ⟨hs.trans r.2.1,r.2.2.trans ht⟩)
  calc
    _ = ∫ b, ∫ r : Icc s t, f b r ∂volume ∂siteWienerLaw n :=
      integral_congr_ae (ae_of_all _ fun b => (integral_subtype measurableSet_Icc _).symm)
    _ = ∫ r : Icc s t, ∫ b, f b r ∂siteWienerLaw n := integral_integral_swap hi
    _ = _ := integral_subtype measurableSet_Icc (fun r : ℝ =>
      ∫ b, G (drivenPath ω ε z τ hτ r b) ∂siteWienerLaw n)

theorem pathWindowIntegral_restart {n} (ω : ℝ) (e s : ℝ≥0) (z : State n) (G : State n → ℝ)
    {τ t : ℝ} (hτ : 0 ≤ τ) (hst : (s:ℝ) ≤ t) (ht : t ≤ τ) (b : WienerField n) :
    pathWindowIntegral ω e z G τ hτ s t b = pathWindowIntegral ω e (drivenPath ω e z τ hτ s b)
      G (t-s) (sub_nonneg.mpr hst) 0 (t-s) (futureWienerField (s/e) b) := by
  let d := t-(s:ℝ)
  have hd : 0 ≤ d := sub_nonneg.mpr hst
  have eqt : (s:ℝ)+d = t := by dsimp [d]; ring
  let g := fun r => G (drivenPath ω e z τ hτ r b)
  have shift : (∫ r in Icc (s:ℝ) t, g r) = ∫ r in Icc 0 d, g (s+r) := by
    rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hst,
      ← intervalIntegral.integral_of_le hd,intervalIntegral.integral_comp_add_left,add_zero,eqt]
  apply shift.trans
  exact setIntegral_congr_fun measurableSet_Icc fun r hr =>
    congrArg G (drivenPath_restart_window ω e s z hτ hd (eqt ▸ ht) b hr)

/-- A measurable restart cost, centered at every deterministic state, is centered
conditionally on the actual physical past. -/
theorem condExp_restart_cost {n} (ω : ℝ) (e s : ℝ≥0) (z : State n) {τ : ℝ} (hτ : 0 ≤ τ)
    (hs : (s:ℝ) ≤ τ) {K : State n × WienerField n → ℝ} (mK : Measurable K)
    (center : ∀ x, (∫ b, K (x,b) ∂siteWienerLaw n) = 0)
    {U : WienerField n → ℝ} (hU : Integrable U (siteWienerLaw n))
    (restart : ∀ b, U b = K (drivenPath ω e z τ hτ s b,futureWienerField (s/e) b)) :
    (siteWienerLaw n)[U | physicalFiltration n e s] =ᵐ[siteWienerLaw n] 0 := by
  have eq := funext restart
  rw [eq] at hU ⊢
  apply centered_future_condExp (measurable_stoppedWienerField (s/e))
    (indepFun_stopped_futureWienerField n (s/e)) (futureWienerField_hasLaw n (s/e)) _ K mK center hU
  exact measurable_drivenPath_from_history ω e s (measurable_const (a:=z))
    (W:=id) (measurable_stoppedWienerField_physical n e s) hτ ⟨s.2,hs⟩ le_rfl

end H2Path.Model.ResearchQuestion
