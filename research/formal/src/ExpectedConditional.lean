import ConditionalSlowQuadraticDynkin

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace H2Path.Model.ResearchQuestion

/- Independent statement checks. The following local notation expands into
the original physical state and the requested observable, generator, and time
integral; the examples do not use aliases for the increment or the process. -/
variable {n : ℕ} {ω ε τ : ℝ} (hω : 0 < ω) (hε : 0 < ε) (hτ : 0 ≤ τ)
    (B : BilinearForm n) (hB : ∀ x y, B x y = B y x)
local notation "scale" => (NNReal.mk ε (le_of_lt hε))
local notation "physicalState" => (fun (z : State n) (t : ℝ) (b : WienerField n) =>
  referenceState ω (wienerAngle ε b) (continuous_wienerAngle ε b) z τ hτ t)
local notation "observable" => (fun x : State n => B x x / 2)
local notation "generator" => (fun x : State n =>
  B x (elasticDrift ω x) + (1/4 : ℝ) * ∑ i : Site n,
    (B (siteRotation i x) (siteRotation i x) + B x (siteRotation i (siteRotation i x))))
local notation "increment" => (fun (z : State n) (s t : ℝ) (b : WienerField n) =>
  observable (physicalState z t b) - observable (physicalState z s b) -
    ∫ r in Icc s t, generator (physicalState z r b))
open private measurable_physicalAngle from ConditionalNatural
local notation "angleFil" => (Filtration.natural
  (fun (u : ℝ≥0) (b : WienerField n) => wienerAngle (scale:ℝ) b u)
  (fun u => Measurable.stronglyMeasurable (measurable_physicalAngle n scale u)))

-- The two deterministic initial-state assertions, for arbitrary positive real ε.
include hω hε hB in
example (z : State n) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ τ) :
    (siteWienerLaw n)[increment z s t | angleFil ⟨s,hs⟩] =ᵐ[siteWienerLaw n] 0 := by
  have he : 0 < scale := hε
  rw [← physicalFiltration_eq_natural_wienerAngle n he.ne']
  exact fixedInitial_conditional_quadratic_dynkin hω he z B hB hτ ⟨s,hs⟩ hst ht

include hω hB in
example (z : State n) :
    Martingale (fun t : Icc (0:ℝ) τ => increment z 0 t)
      (referenceWindowFiltration n scale τ) (siteWienerLaw n) :=
  fixedInitial_reference_martingale hω (show 0 < scale from hε) z B hB hτ

example (t : Icc (0:ℝ) τ) :
    referenceWindowFiltration n scale τ t = angleFil ⟨t,t.2.1⟩ := by
  have he : 0 < scale := hε
  rw [← physicalFiltration_eq_natural_wienerAngle n he.ne']
  rfl

-- Continuity is pathwise for every physical initial state and every stored field.
example (z : State n) (b : WienerField n) :
    ContinuousOn (fun t => increment z 0 t b) (Icc 0 τ) :=
  continuousOn_referenceMartingaleProcess ω ε z B hτ b


variable {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ)
local notation "slowWiener" => (Measure.prod (slowLaw laws n) (siteWienerLaw n))

-- The initial information consists of the physical state and the physical angles.
include hω hε hB hl in
example {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ τ) :
    slowWiener[(fun p : State n × WienerField n => increment p.1 s t p.2) |
      MeasurableSpace.prod inferInstance (angleFil ⟨s,hs⟩)] =ᵐ[slowWiener] 0 := by
  have he : 0 < scale := hε
  rw [← physicalFiltration_eq_natural_wienerAngle n he.ne']
  exact slowLaw_conditional_quadratic_dynkin hω hl he B hB hτ hs hst ht

include hω hB hl in
example :
    Martingale (fun (t : Icc (0:ℝ) τ) (p : State n × WienerField n) => increment p.1 0 t p.2)
      (jointReferenceWindowFiltration n scale τ) slowWiener :=
  slowLaw_reference_martingale hω hl (show 0 < scale from hε) B hB hτ

example (t : Icc (0:ℝ) τ) :
    jointReferenceWindowFiltration n scale τ t =
      MeasurableSpace.prod inferInstance (angleFil ⟨t,t.2.1⟩) := by
  have he : 0 < scale := hε
  rw [← physicalFiltration_eq_natural_wienerAngle n he.ne']
  rfl

include hω hl in
example (t : Icc (0:ℝ) τ) :
    Integrable (fun p : State n × WienerField n => increment p.1 0 t p.2) slowWiener :=
  integrable_slow_referenceMartingaleProcess hω hl ε B hτ t.2

end H2Path.Model.ResearchQuestion
