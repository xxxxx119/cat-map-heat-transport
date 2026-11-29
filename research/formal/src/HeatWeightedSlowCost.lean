import HeatWeightedCost

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace H2Path.Model.ResearchQuestion

attribute [local instance] Measure.Subtype.measureSpace

private local instance finiteTimeVolume (t : ℝ) : IsFiniteMeasure (volume : Measure (Icc 0 t)) := by
  constructor
  change (Measure.comap Subtype.val (volume : Measure ℝ)) (univ : Set (Icc 0 t)) < ⊤
  rw [comap_subtype_coe_apply measurableSet_Icc, image_univ, Subtype.range_coe_subtype]
  exact isCompact_Icc.measure_lt_top

theorem slow_energy_window_fubini {n} {ω : ℝ} (hω : 0 < ω) {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (hl : legalInitial ω laws ρ) (ε : ℝ) (f : ℝ → State n → ℝ) (cf : Continuous (Function.uncurry f))
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : t ∈ Icc 0 τ) :
    (∫ z, ∫ r in Icc 0 t, ∫ b, f r (drivenPath ω ε z τ hτ r b) ∂siteWienerLaw n ∂volume ∂slowLaw laws n) =
      ∫ r in Icc 0 t, ∫ p : State n × WienerField n, f r (drivenPath ω ε p.1 τ hτ r p.2)
        ∂(slowLaw laws n).prod (siteWienerLaw n) := by
  let W := siteWienerLaw n
  let P := (slowLaw laws n).prod W
  let R := Real.sqrt (2*size n)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=t) |>.prod
    (isCompact_closedBall (0 : State n) (max (R/ω) R))).exists_bound_of_continuousOn cf.continuousOn
  have shell (r : Icc 0 t) (x : State n) (hx : totalEnergy ω x = size n) : ‖f r x‖ ≤ C := by
    apply hC (r,x)
    refine ⟨r.2,?_⟩
    simpa [Metric.mem_closedBall,R,hx] using norm_le_of_energy_eq hω x x rfl
  let X (p : State n × WienerField n) (r : Icc 0 t) := f r (drivenPath ω ε p.1 τ hτ r p.2)
  have mX : Continuous (Function.uncurry X) := by
    have ha (i : Site n) : Continuous (fun p : (State n × WienerField n) × ℝ =>
        wienerAngle ε p.1.2 p.2 i) := by unfold wienerAngle; fun_prop
    have H := continuous_referenceState_family ω (fun p : State n × WienerField n => wienerAngle ε p.2)
      (fun p => continuous_wienerAngle ε p.2) ha Prod.fst continuous_fst hτ
    let inc (r : Icc 0 t) : Icc 0 τ := ⟨r,r.2.1,r.2.2.trans ht.2⟩
    have ci : Continuous inc := continuous_subtype_val.subtype_mk _
    exact cf.comp ((continuous_subtype_val.comp continuous_snd).prodMk
      (H.comp (continuous_fst.prodMk (ci.comp continuous_snd))))
  have bound (z : State n) (hz : totalEnergy ω z = size n) (b : WienerField n) (r : Icc 0 t) :
      ‖X (z,b) r‖ ≤ C := shell r _ ((referenceState_totalEnergy _ _ _ _ _ hτ ⟨r.2.1,r.2.2.trans ht.2⟩).trans hz)
  let Y (z : State n) (r : Icc 0 t) := ∫ b, X (z,b) r ∂W
  have mY : StronglyMeasurable (Function.uncurry Y) := by
    let swap (q : (State n × Icc 0 t) × WienerField n) := ((q.1.1,q.2),q.1.2)
    have cs : Continuous swap := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
      (continuous_snd.comp continuous_fst)
    exact (mX.comp cs).stronglyMeasurable.integral_prod_right' (ν:=W)
  have iY : Integrable (Function.uncurry Y) ((slowLaw laws n).prod volume) := by
    apply Integrable.of_bound mY.aestronglyMeasurable C
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (slowLaw_ae_energy hl n)] with p hp
    change ‖∫ b, X (p.1,b) p.2 ∂W‖ ≤ C
    simpa only [probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ:=W) (ae_of_all _ fun b => bound p.1 hp b p.2)
  have iX (r : Icc 0 t) : Integrable (fun p => X p r) P := by
    apply Integrable.of_bound (mX.comp (continuous_id.prodMk (continuous_const (y:=r)))).aestronglyMeasurable C
    filter_upwards [slowWienerLaw_ae_energy hl n] with p hp
    exact bound p.1 hp p.2 r
  calc
    _ = ∫ z, ∫ r : Icc 0 t, Y z r ∂volume ∂slowLaw laws n :=
      integral_congr_ae (ae_of_all _ fun z => (integral_subtype measurableSet_Icc _).symm)
    _ = ∫ r : Icc 0 t, ∫ z, Y z r ∂slowLaw laws n := integral_integral_swap iY
    _ = ∫ r : Icc 0 t, ∫ p, X p r ∂P :=
      integral_congr_ae (ae_of_all _ fun r => (integral_prod _ (iX r)).symm)
    _ = _ := integral_subtype measurableSet_Icc (fun r : ℝ => ∫ p : State n × WienerField n,
      f r (drivenPath ω ε p.1 τ hτ r p.2) ∂P)

theorem heat_slow_cost {n} {ι : Type*} [Fintype ι] {ω ε : ℝ} (hω : 0 < ω)
    {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ)
    (he : 0 < ε) (B : ι → BilinearForm n) (hB : ∀ i x y, B i x y = B i y x)
    (c dc : ℝ → ι → ℝ) (hc : ∀ i r, HasDerivAt (fun v => c v i) (dc r i) r)
    {τ : ℝ} (hτ : 0 ≤ τ) (cancel : ∀ r ∈ Icc 0 τ, ∀ x, ∑ i,
      (dc r i * quadraticValue (B i) x + c r i * quadraticGenerator ω (B i) x) = 0)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    (∫ p : State n × WienerField n,
      (weightedHeatValue B c t (drivenPath ω ε p.1 τ hτ t p.2) - weightedHeatValue B c 0 p.1)^2
      ∂(slowLaw laws n).prod (siteWienerLaw n)) = ∫ r in Icc 0 t, ∫ p : State n × WienerField n,
        weightedHeatBracket B c r (drivenPath ω ε p.1 τ hτ r p.2) ∂(slowLaw laws n).prod (siteWienerLaw n) := by
  let μ := (slowLaw laws n).prod (siteWienerLaw n)
  let V (r : ℝ) := weightedHeatValue B c r
  let K (p : State n × WienerField n) := (V t (drivenPath ω ε p.1 τ hτ t p.2) - V 0 p.1)^2
  obtain ⟨C,hC⟩ := continuousObservable_shell_bound hω (continuous_weightedHeatValue B c t)
  obtain ⟨D,hD⟩ := continuousObservable_shell_bound hω (continuous_weightedHeatValue B c 0)
  have ki : Integrable K μ := by
    apply Integrable.of_bound ((((continuous_weightedHeatValue B c t).comp
      (continuous_drivenPath_joint_at_time ω ε hτ t ht)).sub
      ((continuous_weightedHeatValue B c 0).comp continuous_fst)).pow 2).aestronglyMeasurable ((C+D)^2)
    filter_upwards [slowWienerLaw_ae_energy hl n] with p hp
    have hb := (norm_sub_le (V t (drivenPath ω ε p.1 τ hτ t p.2)) (V 0 p.1)).trans (add_le_add
      (hC _ ((referenceState_totalEnergy _ _ _ _ _ hτ ht).trans hp)) (hD _ hp))
    change ‖(V t (drivenPath ω ε p.1 τ hτ t p.2) - V 0 p.1)^2‖ ≤ _
    rw [norm_pow]
    gcongr
  have cc (i : ι) : Continuous (fun r => c r i) := continuous_iff_continuousAt.mpr fun r => (hc i r).continuousAt
  have cb : Continuous (Function.uncurry (weightedHeatBracket B c)) := continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (((cc i).comp continuous_fst).mul ((cc j).comp continuous_fst)).mul
      ((continuous_quadraticBracket (B i) (B j)).comp continuous_snd)
  change (∫ p, K p ∂μ) = _
  rw [integral_prod _ ki,← slow_energy_window_fubini hω hl ε _ cb hτ ht]
  exact integral_congr_ae (ae_of_all _ fun z => heat_fixed_cost hω he z B hB c dc hc hτ cancel ht)

end H2Path.Model.ResearchQuestion
