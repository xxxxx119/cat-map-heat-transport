import H2Analysis.Model
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Identification of the original slow and fast marginal. The clock is projected out. -/
noncomputable section
open Set MeasureTheory MeasurableSpace
open scoped ENNReal BigOperators

namespace H2Path.Model

/-- Normalized Lebesgue measure on the representatives of one circle coordinate. -/
def coordinateHaar : Measure ℝ := volume.restrict unitInterval

instance : IsProbabilityMeasure coordinateHaar := by
  constructor
  simp [coordinateHaar, unitInterval, Real.volume_Ico]

/-- Independent normalized Haar coordinates at all sites. -/
def fieldHaar (n : ℕ) : Measure (Field n) :=
  Measure.pi (fun _ : Site n => Measure.pi (fun _ : Fin 2 => coordinateHaar))

instance (n : ℕ) : IsProbabilityMeasure (fieldHaar n) := by
  unfold fieldHaar
  infer_instance

private def clippedUpper (b : ℝ) : ℝ := min 1 (max 0 b)

private theorem mem_clippedUpper {x : ℝ} (hx : x ∈ unitInterval) (b : ℝ) :
    x ∈ Iio b ↔ x ∈ Ico 0 (clippedUpper b) := by
  simp [clippedUpper, mem_Ico, mem_Iio, lt_min_iff, lt_max_iff, hx.1, hx.2, not_lt.mpr hx.1]

private theorem coordinateHaar_Iio (b : ℝ) :
    coordinateHaar (Iio b) = ENNReal.ofReal (clippedUpper b) := by
  rw [coordinateHaar, Measure.restrict_apply measurableSet_Iio]
  have h : Iio b ∩ unitInterval = Ico 0 (clippedUpper b) := by
    ext x
    by_cases hx : x ∈ unitInterval
    · simp [hx, mem_clippedUpper hx b]
    · have hnot : x ∉ Ico 0 (clippedUpper b) := by
        intro hx'
        exact hx ⟨hx'.1, hx'.2.trans_le (min_le_left _ _)⟩
      simp [hx, hnot]
  rw [h, Real.volume_Ico, sub_zero]

private abbrev raySets : Set (Set ℝ) := range Iio
private abbrev boxes {ι X : Type*} (C : Set (Set X)) : Set (Set (ι → X)) :=
  (Set.pi univ) '' (Set.pi univ fun _ : ι => C)

private theorem rays_span : IsCountablySpanning raySets := by
  refine ⟨fun k : ℕ => Iio (k : ℝ), fun k => ⟨(k : ℝ), rfl⟩, ?_⟩
  ext x
  simpa using exists_nat_gt x

private theorem rays_generate : generateFrom raySets = (inferInstance : MeasurableSpace ℝ) :=
  (borel_eq_generateFrom_Iio ℝ).symm.trans BorelSpace.measurable_eq.symm

/-- The original rectangle condition uniquely specifies the joint slow/fast Borel law. -/
theorem slow_fast_marginal {n : ℕ} (μ : Measure (Sample n)) [IsProbabilityMeasure μ]
    (hdom : fastInFundamentalDomain μ) (hrect : independentHaarRectangles μ) :
    μ.map (fun w => (w.1, w.2.1)) = (μ.map Prod.fst).prod (fieldHaar n) := by
  let C : Set (Set (State n)) := {A | MeasurableSet A}
  let D : Set (Set Plane) := boxes raySets
  let E : Set (Set (Field n)) := boxes D
  have hD : generateFrom D = (inferInstance : MeasurableSpace Plane) :=
    generateFrom_eq_pi (fun _ => rays_generate) (fun _ => rays_span)
  have hDs : IsCountablySpanning D := IsCountablySpanning.pi (fun _ => rays_span)
  have hE : generateFrom E = (inferInstance : MeasurableSpace (Field n)) :=
    generateFrom_eq_pi (fun _ => hD) (fun _ => hDs)
  have hEs : IsCountablySpanning E := IsCountablySpanning.pi (fun _ => hDs)
  have hEp : IsPiSystem E := IsPiSystem.pi (fun _ => IsPiSystem.pi (fun _ => isPiSystem_Iio))
  have hm : Measurable (fun w : Sample n => (w.1, w.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  refine ext_of_generate_finite (image2 (· ×ˢ ·) C E)
    (generateFrom_eq_prod generateFrom_measurableSet hE isCountablySpanning_measurableSet hEs).symm
    (isPiSystem_measurableSet.prod hEp) ?_ ?_
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    obtain ⟨s, hs, rfl⟩ := hB
    have hs' : ∀ i, s i ∈ D := mem_univ_pi.mp hs
    choose u hu hu' using hs'
    have hu'' : ∀ i d, u i d ∈ raySets := fun i => mem_univ_pi.mp (hu i)
    choose b hb using hu''
    have hsbox : ∀ i, s i = Set.pi univ (fun d => Iio (b i d)) := by
      intro i
      rw [← hu' i]
      congr 1
      exact funext (fun d => (hb i d).symm)
    let box := Set.pi univ (fun i : Site n => Set.pi univ (fun d : Fin 2 => Iio (b i d)))
    have hbox : MeasurableSet box :=
      MeasurableSet.univ_pi (fun i => MeasurableSet.univ_pi (fun d => measurableSet_Iio))
    rw [funext hsbox]
    change μ.map _ (A ×ˢ box) = ((μ.map Prod.fst).prod (fieldHaar n)) (A ×ˢ box)
    rw [Measure.map_apply hm (MeasurableSet.prod hA hbox), Measure.prod_prod,
      Measure.map_apply measurable_fst hA]
    have hmass : fieldHaar n box = ∏ i, ∏ d, ENNReal.ofReal (clippedUpper (b i d)) := by
      simp [fieldHaar, box, Measure.pi_pi, coordinateHaar_Iio]
    rw [hmass]
    have heq : (fun w : Sample n => (w.1, w.2.1)) ⁻¹' (A ×ˢ box) =ᵐ[μ]
        {w | w.1 ∈ A ∧ ∀ i d, w.2.1 i d ∈ Ico 0 (clippedUpper (b i d))} := by
      filter_upwards [hdom] with w hw
      change (w.1 ∈ A ∧ w.2.1 ∈ box) ↔ (w.1 ∈ A ∧ _)
      apply and_congr_right
      intro _
      simp only [box, mem_univ_pi]
      exact forall_congr' (fun i => forall_congr' (fun d => mem_clippedUpper (hw i d) _))
    rw [measure_congr heq]
    simpa only [sub_zero, Set.preimage] using hrect A hA (fun _ _ => 0) (fun i d => clippedUpper (b i d))
      (fun _ _ => ⟨le_rfl, le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩)
  · simp [Measure.map_apply hm]

theorem legalInitial_slow_fast_marginal {ω : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (h : legalInitial ω laws ρ) (n : ℕ) :
    (laws n : Measure (Sample n)).map (fun w => (w.1, w.2.1)) =
      ((laws n : Measure (Sample n)).map Prod.fst).prod (fieldHaar n) :=
  slow_fast_marginal _ (h.2.1 n).2.1 (h.2.1 n).2.2

theorem legalInitial_fast_marginal {ω : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (h : legalInitial ω laws ρ) (n : ℕ) :
    (laws n : Measure (Sample n)).map (fun w => w.2.1) = fieldHaar n := by
  have hm : Measurable (fun w : Sample n => (w.1, w.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have he := congrArg (Measure.map (Prod.snd : State n × Field n → Field n))
    (legalInitial_slow_fast_marginal h n)
  simpa [Function.comp_def, Measure.map_map measurable_snd hm, Measure.map_snd_prod,
    Measure.map_apply measurable_fst] using he

end H2Path.Model
