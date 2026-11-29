import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Tactic.Linarith

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace H2Path

/-- At least one observation time exceeds a tolerance. The index type may be uncountable. -/
def pathBad {P I X : Type*} [PseudoMetricSpace X] (ev : P → I → X)
    (target : I → X) (r : ℝ) : Set P :=
  ⋃ t, {p | r < dist (ev p t) (target t)}

theorem isOpen_pathBad {P I X : Type*} [TopologicalSpace P] [PseudoMetricSpace X]
    (ev : P → I → X) (he : ∀ t, Continuous (fun p => ev p t))
    (target : I → X) (r : ℝ) : IsOpen (pathBad ev target r) :=
  isOpen_iUnion fun t => isOpen_lt continuous_const ((he t).dist continuous_const)

/-- Subadditivity on one coupling with original-law return, for the event over *all* times. -/
theorem path_law_bound {Ω P I X : Type*} [MeasurableSpace Ω] [TopologicalSpace P]
    [MeasurableSpace P] [OpensMeasurableSpace P] [PseudoMetricSpace X]
    (ev : P → I → X) (he : ∀ t, Continuous (fun p => ev p t))
    (target : I → X) (r : ℝ) (κ : Measure Ω) (μ : Measure P)
    (cat ref : Ω → P) (hc : Measurable cat) (hLaw : κ.map cat = μ) :
    μ (pathBad ev target r) ≤
      κ {w | ∃ t, r / 2 < dist (ev (cat w) t) (ev (ref w) t)} +
      κ (ref ⁻¹' pathBad ev target (r / 2)) := by
  rw [← hLaw, Measure.map_apply hc (isOpen_pathBad ev he target r).measurableSet]
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro w hw
  obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hw
  change r < dist (ev (cat w) t) (target t) at ht
  by_cases h : r / 2 < dist (ev (cat w) t) (ev (ref w) t)
  · exact Or.inl ⟨t, h⟩
  · apply Or.inr
    apply Set.mem_iUnion.mpr
    refine ⟨t, ?_⟩
    change r / 2 < dist (ev (ref w) t) (target t)
    have htri := dist_triangle (ev (cat w) t) (ev (ref w) t) (target t)
    linarith

/-- Probability-space domains and couplings may vary with N. The comparison and the
reference limit are explicit inputs; this theorem only transports them to the original law. -/
theorem path_law_transfer {P I X : Type*} [TopologicalSpace P] [MeasurableSpace P]
    [OpensMeasurableSpace P] [PseudoMetricSpace X]
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)]
    (κ : (n : ℕ) → Measure (Ω n)) (μ : ℕ → Measure P)
    (cat ref : (n : ℕ) → Ω n → P) (hc : ∀ n, Measurable (cat n))
    (hLaw : ∀ n, (κ n).map (cat n) = μ n)
    (ev : P → I → X) (he : ∀ t, Continuous (fun p => ev p t)) (target : I → X)
    (hComp : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n => κ n {w | ∃ t, δ < dist (ev (cat n w) t) (ev (ref n w) t)})
      atTop (𝓝 0))
    (hRef : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n => κ n (ref n ⁻¹' pathBad ev target δ)) atTop (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n => μ n (pathBad ev target δ)) atTop (𝓝 0) := by
  intro δ hδ
  have hhalf : 0 < δ / 2 := half_pos hδ
  have hsum := (hComp _ hhalf).add (hRef _ hhalf)
  rw [add_zero] at hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) (fun n => path_law_bound ev he target δ (κ n) (μ n)
      (cat n) (ref n) (hc n) (hLaw n))

end H2Path

