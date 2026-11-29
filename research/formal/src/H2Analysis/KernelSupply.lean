import H2Analysis.MeasurableCat
import H2Analysis.MomentCost
import H2Analysis.ReferenceGrid
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal ProbabilityTheory

namespace H2Path.Model

/-- Extend the entire original sample by drawing a driver conditionally on its fast field.
In particular this construction retains the sample's original common clock. -/
def fastDriverJoint {n : ℕ} {D : Type*} [MeasurableSpace D]
    (μ : ProbabilityMeasure (Sample n)) (K : Kernel (Field n) D) [IsMarkovKernel K] :
    ProbabilityMeasure (Sample n × D) :=
  ⟨(μ : Measure (Sample n)) ⊗ₘ K.comap (fun w : Sample n => w.2.1) measurable_snd.fst,
    inferInstance⟩

theorem fastDriverJoint_original {n : ℕ} {D : Type*} [MeasurableSpace D]
    (μ : ProbabilityMeasure (Sample n)) (K : Kernel (Field n) D) [IsMarkovKernel K] :
    (fastDriverJoint μ K : Measure (Sample n × D)).map Prod.fst = μ :=
  Measure.fst_compProd _ _

theorem fastDriverJoint_ae_original {n : ℕ} {D : Type*} [MeasurableSpace D]
    (μ : ProbabilityMeasure (Sample n)) (K : Kernel (Field n) D) [IsMarkovKernel K]
    {P : Sample n → Prop} (h : ∀ᵐ w ∂(μ : Measure (Sample n)), P w) :
    ∀ᵐ x ∂(fastDriverJoint μ K : Measure (Sample n × D)), P x.1 := by
  apply ae_of_ae_map measurable_fst.aemeasurable
  rwa [fastDriverJoint_original]

/-- Projection onto the coordinates used by the fast-process coupling recovers precisely
the Markov extension of the fast marginal. -/
theorem fastDriverJoint_fastDriver {n : ℕ} {D : Type*} [MeasurableSpace D]
    (μ : ProbabilityMeasure (Sample n)) (K : Kernel (Field n) D) [IsMarkovKernel K] :
    (fastDriverJoint μ K : Measure (Sample n × D)).map (fun x => (x.1.2.1, x.2)) =
      ((μ : Measure (Sample n)).map (fun w => w.2.1)) ⊗ₘ K := by
  let f := fun x : Sample n × D => (x.1.2.1, x.2)
  have hf : Measurable f := measurable_fst.snd.fst.prodMk measurable_snd
  ext s hs
  rw [Measure.map_apply hf hs, Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_snd.fst]
  exact Measure.compProd_apply (hs.preimage hf)

/-- A coupling of a fast field and a whole driver on a nonempty standard Borel space lifts
to the original sample. Both projected laws are exact, even for dependent clocks. -/
theorem exists_joint_of_fastDriverLaw {n : ℕ} {D : Type*} [MeasurableSpace D]
    [StandardBorelSpace D] [Nonempty D] (μ : ProbabilityMeasure (Sample n))
    (ν : ProbabilityMeasure (Field n × D))
    (hfast : (μ : Measure (Sample n)).map (fun w => w.2.1) = (ν : Measure (Field n × D)).fst) :
    ∃ κ : ProbabilityMeasure (Sample n × D),
      (κ : Measure (Sample n × D)).map Prod.fst = μ ∧
      (κ : Measure (Sample n × D)).map (fun x => (x.1.2.1, x.2)) = ν := by
  let K := (ν : Measure (Field n × D)).condKernel
  refine ⟨fastDriverJoint μ K, fastDriverJoint_original μ K, ?_⟩
  rw [fastDriverJoint_fastDriver, hfast]
  exact Measure.disintegrate _ _

/-- Assemble the probabilistic supply from a per-mode squared comparison cost, fixed-time
reference estimates and a probabilistic modulus. Each driver is shared by every mode.
The pathwise bound is required only almost surely, simultaneously over the time interval. -/
def modeCoupling_of_kernel_cost_grid {ω T α : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    {ε : ℕ → ℝ} (hα : 4 < α) (hT : 0 ≤ T)
    (hε : ∀ n, 0 < ε n ∧ ε n ≤ (size n)^(-α))
    (D : ℕ → Type*) [∀ n, MeasurableSpace (D n)]
    (K : (n : ℕ) → Kernel (Field n) (D n)) [∀ n, IsMarkovKernel (K n)]
    (R : (n : ℕ) → Sample n × D n → ℝ → State n)
    (hPC : ∀ j : ℕ, ∃ (C : ℝ) (Z : (n : ℕ) → Sample n × D n → ℝ≥0∞),
      (∀ n, AEMeasurable (Z n) (fastDriverJoint (laws n) (K n) : Measure _)) ∧
      (∀ n, ∀ᵐ x ∂(fastDriverJoint (laws n) (K n) : Measure _), ∀ t ∈ Icc 0 T,
        ENNReal.ofReal ((catMode ω (ε n) x.1 t j - observe ω (R n x t) (trigTest j))^2) ≤ Z n x) ∧
      (∀ n, (∫⁻ x, Z n x ∂(fastDriverJoint (laws n) (K n) : Measure _)) ≤
        ENNReal.ofReal (C * H2Path.comparisonBudget (size n) (ε n) T)))
    (hfixed : ∀ (j : ℕ) (t : ℝ), t ∈ Icc 0 T → ∀ r : ℝ, 0 < r →
      Tendsto (fun n => (fastDriverJoint (laws n) (K n) : Measure _)
        {x | r < |observe ω (R n x t) (trigTest j) - heatMode ω ρ t j|}) atTop (𝓝 0))
    (hmod : ∀ (j : ℕ) (r : ℝ), 0 < r → ∀ η : ℝ≥0∞, 0 < η → ∃ h : ℝ, 0 < h ∧
      ∀ᶠ n in atTop, (fastDriverJoint (laws n) (K n) : Measure _) (modeModulusEvent T h r
        (fun x t => observe ω (R n x t) (trigTest j))) ≤ η) :
    ModeCoupling ω laws ρ T ε (fun n => Sample n × D n) where
  joint n := fastDriverJoint (laws n) (K n)
  sample _ := Prod.fst
  reference := R
  sampleMeasurable _ := measurable_fst
  exactMarginal n := fastDriverJoint_original (laws n) (K n)
  badMeasurable n δ _ := measurableSet_badEvent ω (hε n).1 T δ ρ
  refLimit := reference_modes_from_grid _ R ω T ρ hfixed hmod
  comparison := by
    classical
    intro j r hr
    obtain ⟨C,Z,hZ,hm,hcost⟩ := hPC j
    let err (n : ℕ) (x : Sample n × D n) (t : Icc (0 : ℝ) T) :=
      catMode ω (ε n) x.1 t j - observe ω (R n x t) (trigTest j)
    let bounded (n : ℕ) (x : Sample n × D n) (t : Icc (0 : ℝ) T) :=
      if ENNReal.ofReal ((err n x t)^2) ≤ Z n x then err n x t else 0
    have hb n x t : ENNReal.ofReal ((bounded n x t)^2) ≤ Z n x := by
      dsimp only [bounded]
      split_ifs with h
      · exact h
      · simp
    have he := H2Path.pc_second_moment_to_path_probability _ _ bounded Z hZ hb α T C hα hT ε
      (by simpa [size, Nat.cast_add, Nat.cast_ofNat] using hε)
      (by simpa [size, Nat.cast_add, Nat.cast_ofNat] using hcost) r hr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun _ => zero_le)
    intro n
    apply measure_mono_ae
    filter_upwards [hm n] with x hx
    rintro ⟨t, ht, h⟩
    exact ⟨⟨t,ht⟩, by simpa only [bounded, ite_eq_left (hx t ht), err] using h⟩

end H2Path.Model
