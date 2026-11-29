import H2Analysis.PhysicalSupply
import H2Analysis.ReferenceMeasurable
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal Topology BigOperators

namespace H2Path.Model

open private continuous_referenceVelocity_apply from H2Analysis.ReferenceMeasurable

/-- Joint continuity of the gauge trajectory initialized by the raw slow state. -/
theorem continuous_raw_wienerCurve {n : ℕ} (ω ε : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    Continuous (fun x : (State n × WienerField n) × Icc 0 τ =>
      referenceCurve ω (wienerAngle ε x.1.2) (continuous_wienerAngle ε x.1.2) x.1.1 τ hτ x.2) := by
  let u (p : State n × WienerField n) := referenceCurve ω (wienerAngle ε p.2) (continuous_wienerAngle ε p.2) p.1 τ hτ
  let F (p : State n × WienerField n) (s : ℝ) := referenceVelocity ω (wienerAngle ε p.2 s)
  have hsol (p : State n × WienerField n) : IsIntegralCurveOn (u p) (F p) (Icc 0 τ) := referenceCurve_solves _ _ _ _ _ _
  have ha (i : Site n) : Continuous (fun x : (State n × WienerField n) × Icc 0 τ => wienerAngle ε x.1.2 x.2 i) := by
    unfold wienerAngle
    fun_prop
  apply continuous_parametric_curves hτ (referenceBound ω) F u hsol
  · simpa only [u, referenceCurve_initial] using (continuous_fst : Continuous (Prod.fst : State n × WienerField n → State n))
  · exact fun p s => referenceVelocity_lipschitz ω (wienerAngle ε p.2 s)
  · intro p
    exact continuous_referenceVelocity_apply ω ha ((hsol p).continuousOn.domRestrict.comp continuous_snd)

end H2Path.Model
