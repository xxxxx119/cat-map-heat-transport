import H2Analysis.Model
import H2Analysis.WeakMetric
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Tactic.Linarith

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators

namespace H2Path.Model

/-- One Fourier observation of the actual, common-clock cat path in macroscopic time. -/
def catMode {n : ℕ} (ω ε : ℝ) (w : Sample n) (t : ℝ) (j : ℕ) : ℝ :=
  observe ω (catState ω ε w ((size n)^2*t)) (trigTest j)

/-- A single test can violate the tolerance at an arbitrary time in the full interval. -/
def modeErrorEvent {Ω : Type*} (T r : ℝ) (f : Ω → ℝ → ℝ) : Set Ω :=
  {w | ∃ t ∈ Icc (0 : ℝ) T, r < |f w t|}

/-- Conditional inputs at fixed parameters. The reference state is indexed by
macroscopic time. The same sample map and reference path are shared by every test.
PC and reference convergence are only requested for individual Fourier tests. -/
structure ModeCoupling (ω : ℝ) (laws : Laws) (ρ : ProbabilityMeasure ℝ)
    (T : ℝ) (ε : ℕ → ℝ) (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] where
  joint : (n : ℕ) → ProbabilityMeasure (Ω n)
  sample : (n : ℕ) → Ω n → Sample n
  reference : (n : ℕ) → Ω n → ℝ → State n
  sampleMeasurable : ∀ n, Measurable (sample n)
  exactMarginal : ∀ n, (joint n : Measure (Ω n)).map (sample n) = (laws n : Measure (Sample n))
  badMeasurable : ∀ n δ, 0 < δ → MeasurableSet (badEvent (n := n) ω (ε n) T δ ρ)
  comparison : ∀ (j : ℕ) (r : ℝ), 0 < r →
    Tendsto (fun n => (joint n : Measure (Ω n))
      (modeErrorEvent T r (fun w t =>
        catMode ω (ε n) (sample n w) t j - observe ω (reference n w t) (trigTest j))))
      atTop (𝓝 0)
  refLimit : ∀ (j : ℕ) (r : ℝ), 0 < r →
    Tendsto (fun n => (joint n : Measure (Ω n))
      (modeErrorEvent T r (fun w t =>
        observe ω (reference n w t) (trigTest j) - heatMode ω ρ t j)))
      atTop (𝓝 0)

/-- Exact marginal return and the finite-test union bound on the target bad event. -/
theorem cat_limit_from_mode_coupling {ω T : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    {ε : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (c : ModeCoupling ω laws ρ T ε Ω) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => (laws n : Measure (Sample n)) (badEvent ω (ε n) T δ ρ))
      atTop (𝓝 0) := by
  classical
  let r := δ/4
  have hr : 0 < r := by dsimp [r]; linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hδ) (by norm_num : (1/2:ℝ) < 1)
  let A := fun n j => modeErrorEvent T r (fun (w : Ω n) t =>
    catMode ω (ε n) (c.sample n w) t j - observe ω (c.reference n w t) (trigTest j))
  let B := fun n j => modeErrorEvent T r (fun (w : Ω n) t =>
    observe ω (c.reference n w t) (trigTest j) - heatMode ω ρ t j)
  let μ := fun n => (c.joint n : Measure (Ω n))
  have hsum : Tendsto (fun n => ∑ j ∈ Finset.range k, (μ n (A n j) + μ n (B n j)))
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (Finset.range k) (fun j _ =>
        (show Tendsto (fun n => μ n (A n j) + μ n (B n j)) atTop (𝓝 0) by
          simpa using (c.comparison j r hr).add (c.refLimit j r hr))))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le)
  intro n
  change (laws n : Measure (Sample n)) (badEvent ω (ε n) T δ ρ) ≤
    ∑ j ∈ Finset.range k, (μ n (A n j) + μ n (B n j))
  rw [← c.exactMarginal n, Measure.map_apply (c.sampleMeasurable n) (c.badMeasurable n δ hδ)]
  have hsub : (c.sample n) ⁻¹' (badEvent ω (ε n) T δ ρ) ⊆
      ⋃ j ∈ Finset.range k, (A n j ∪ B n j) := by
    intro w hw
    obtain ⟨t, ht, hdist⟩ := hw
    let e := fun j (u : Icc (0:ℝ) T) =>
      catMode ω (ε n) (c.sample n w) u j - heatMode ω ρ u j
    have htr : δ/2 + (1/2:ℝ)^k ≤ δ := by linarith
    have hbad : ∃ u : Icc (0:ℝ) T, δ/2 + (1/2:ℝ)^k <
        ∑' j : ℕ, (1/2:ℝ)^(j+1)*min 1 |e j u| :=
      ⟨⟨t,ht⟩, htr.trans_lt hdist⟩
    obtain ⟨j,hj,u,hu⟩ := H2Path.finite_test_path_event e k (δ/2) (half_pos hδ).le hbad
    apply mem_iUnion.mpr
    refine ⟨j, mem_iUnion.mpr ⟨Finset.mem_range.mpr hj, ?_⟩⟩
    let a := catMode ω (ε n) (c.sample n w) u j
    let b := observe ω (c.reference n w u) (trigTest j)
    let d := heatMode ω ρ u j
    change δ/2 < |a-d| at hu
    by_cases h : r < |a-b|
    · exact Or.inl ⟨u, u.property, h⟩
    · apply Or.inr
      refine ⟨u, u.property, ?_⟩
      change r < |b-d|
      have ht := abs_sub_le a b d
      dsimp [r] at *
      linarith
  calc
    _ ≤ μ n (⋃ j ∈ Finset.range k, (A n j ∪ B n j)) := measure_mono hsub
    _ ≤ ∑ j ∈ Finset.range k, μ n (A n j ∪ B n j) :=
      measure_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum (fun j _ => measure_union_le _ _)

/-- Conditional version with exactly the natural quantifiers in the concrete target.
The supplier must construct a mode coupling for every allowed law and sequence. -/
theorem cat_dynamic_lln_conditional
    (supply : ∀ (ω : ℝ), 0 < ω → ∀ (laws : Laws) (ρ : ProbabilityMeasure ℝ),
      legalInitial ω laws ρ → ∀ α : ℝ, 4 < α → ∀ T : ℝ, 0 ≤ T → ∀ ε : ℕ → ℝ,
      (∀ n, 0 < ε n ∧ ε n ≤ (size n)^(-α)) →
      ∃ (Ω : ℕ → Type) (m : ∀ n, MeasurableSpace (Ω n)),
        Nonempty (@ModeCoupling ω laws ρ T ε Ω m)) : catDynamicLLNTarget := by
  intro ω hω laws ρ hlegal α hα T hT ε hε δ hδ
  obtain ⟨Ω, m, ⟨c⟩⟩ := supply ω hω laws ρ hlegal α hα T hT ε hε
  letI : ∀ n, MeasurableSpace (Ω n) := m
  exact cat_limit_from_mode_coupling c δ hδ

end H2Path.Model
