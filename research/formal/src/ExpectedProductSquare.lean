import ProductConditionalFormula
import ProductConditionalSquare

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace H2Path.Model.ResearchQuestion

variable {n : ℕ} {ω ε τ s t : ℝ} (hω : 0 < ω) (he : 0 < ε) (hτ : 0 ≤ τ)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ τ)
    (B D : BilinearForm n) (hB : ∀ x y, B x y = B y x) (hD : ∀ x y, D x y = D y x)

local notation "ePos" => (NNReal.mk ε (le_of_lt he))
local notation "Z" => (fun (z : State n) (r : ℝ) (b : WienerField n) =>
  referenceState ω (wienerAngle ε b) (continuous_wienerAngle ε b) z τ hτ r)
local notation "Fq" => (fun (A : BilinearForm n) (x : State n) => A x x / 2)
local notation "Gq" => (fun (A : BilinearForm n) (x : State n) =>
  A x (elasticDrift ω x) + (1/4:ℝ) * ∑ i : Site n,
    (A (siteRotation i x) (siteRotation i x) + A x (siteRotation i (siteRotation i x))))
local notation "pairDensity" => (fun x : State n =>
  (1/2:ℝ) * ∑ i : Site n, B x (siteRotation i x) * D x (siteRotation i x))
local notation "productDefect" => (fun (z : State n) (b : WienerField n) =>
  Fq B (Z z t b) * Fq D (Z z t b) - Fq B (Z z s b) * Fq D (Z z s b) -
  ∫ r in Icc s t, Fq B (Z z r b) * Gq D (Z z r b) + Fq D (Z z r b) * Gq B (Z z r b) +
    pairDensity (Z z r b))
local notation "compensated" => (fun (z : State n) (r : ℝ) (b : WienerField n) =>
  Fq B (Z z r b) - Fq B (Z z 0 b) - ∫ u in Icc 0 r, Gq B (Z z u b))
local notation "squareChange" => (fun (z : State n) (b : WienerField n) =>
  (compensated z t b - compensated z s b)^2)
local notation "cost" => (fun (z : State n) (b : WienerField n) =>
  ∫ r in Icc s t, (1/2:ℝ) * ∑ i : Site n, (B (Z z r b) (siteRotation i (Z z r b)))^2)
open private measurable_physicalAngle from ConditionalNatural
local notation "past" => ((Filtration.natural
  (fun (u : ℝ≥0) (b : WienerField n) => wienerAngle (ePos:ℝ) b u)
  (fun u => Measurable.stronglyMeasurable (measurable_physicalAngle n ePos u))) (NNReal.mk s hs))

include hω he hst ht hB hD in
example (z : State n) : (siteWienerLaw n)[productDefect z | past] =ᵐ[siteWienerLaw n] 0 := by
  have ep : 0 < ePos := he
  rw [← physicalFiltration_eq_natural_wienerAngle n ep.ne']
  exact fixedInitial_conditional_product_dynkin hω ep z B D hB hD hτ ⟨s,hs⟩ hst ht

include hω he hst ht hB in
example (z : State n) : Integrable (squareChange z) (siteWienerLaw n) ∧
    Integrable (cost z) (siteWienerLaw n) ∧
    (siteWienerLaw n)[squareChange z | past] =ᵐ[siteWienerLaw n] (siteWienerLaw n)[cost z | past] := by
  have ep : 0 < ePos := he
  rw [← physicalFiltration_eq_natural_wienerAngle n ep.ne']
  have H := fixedInitial_conditional_square_increment hω ep z B hB hτ hs hst ht
  rw [show quadraticBracket B B = fun x => (1/2 : ℝ) * ∑ i : Site n, (B x (siteRotation i x))^2
    from funext (quadraticBracket_self B)] at H
  exact H

variable {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ)
local notation "P" => (Measure.prod (slowLaw laws n) (siteWienerLaw n))
local notation "pastWithInitial" => (MeasurableSpace.prod inferInstance past)

include hω he hst ht hl hB hD in
example : P[fun p : State n × WienerField n => productDefect p.1 p.2 | pastWithInitial] =ᵐ[P] 0 := by
  have ep : 0 < ePos := he
  rw [← physicalFiltration_eq_natural_wienerAngle n ep.ne']
  exact slowLaw_conditional_product_dynkin hω hl ep B D hB hD hτ hs hst ht

include hω he hst ht hl hB in
example :
    Integrable (fun p : State n × WienerField n => squareChange p.1 p.2) P ∧
    Integrable (fun p : State n × WienerField n => cost p.1 p.2) P ∧
    P[fun p : State n × WienerField n => squareChange p.1 p.2 | pastWithInitial] =ᵐ[P]
      P[fun p : State n × WienerField n => cost p.1 p.2 | pastWithInitial] := by
  have ep : 0 < ePos := he
  rw [← physicalFiltration_eq_natural_wienerAngle n ep.ne']
  have H := slowLaw_conditional_square_increment hω hl ep B hB hτ hs hst ht
  rw [show quadraticBracket B B = fun x => (1/2 : ℝ) * ∑ i : Site n, (B x (siteRotation i x))^2
    from funext (quadraticBracket_self B)] at H
  exact H

end H2Path.Model.ResearchQuestion
