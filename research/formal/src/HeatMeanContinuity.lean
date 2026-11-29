import ProductConditionalWindow

noncomputable section
open Set MeasureTheory
namespace H2Path.Model.ResearchQuestion

/-- A continuous family of observables integrated against the original slow law
and the independent Wiener field has a continuous mean on the finite horizon. -/
theorem continuousOn_slow_driven_mean {n} {ω : ℝ} (hω : 0 < ω) {laws : Laws}
    {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (ε : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : ℝ × State n → ℝ) (hf : Continuous f) :
    ContinuousOn (fun r => ∫ p : State n × WienerField n, f (r,drivenPath ω ε p.1 τ hτ r p.2)
      ∂(slowLaw laws n).prod (siteWienerLaw n)) (Icc 0 τ) := by
  let R := Real.sqrt (2*size n)
  let ball := Metric.closedBall (0 : State n) (max (R/ω) R)
  obtain ⟨C,hC⟩ := (isCompact_Icc (α := ℝ) (a := 0) (b := τ) |>.prod
    (isCompact_closedBall (0 : State n) (max (R/ω) R))).exists_bound_of_continuousOn hf.continuousOn
  have hmem (x : State n) (hx : totalEnergy ω x = size n) : x ∈ ball := by
    simpa [ball,R,Metric.mem_closedBall,hx] using norm_le_of_energy_eq hω x x rfl
  apply continuousOn_of_dominated (bound := fun _ => C)
  · intro r hr
    exact (hf.comp (continuous_const.prodMk (continuous_drivenPath_joint_at_time ω ε hτ r hr))).aestronglyMeasurable
  · intro r hr
    filter_upwards [slowWienerLaw_ae_energy hl n] with p hp
    exact hC _ ⟨hr,hmem _ ((referenceState_totalEnergy _ _ _ _ _ hτ hr).trans hp)⟩
  · exact integrable_const _
  · apply ae_of_all
    intro p
    exact hf.comp_continuousOn (continuousOn_id.prodMk (continuousOn_referenceState ω
      (wienerAngle ε p.2) (continuous_wienerAngle ε p.2) p.1 τ hτ))

end H2Path.Model.ResearchQuestion
