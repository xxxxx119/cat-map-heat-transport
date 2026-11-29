import H2Analysis.Marginal
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Set MeasureTheory
open scoped ENNReal BigOperators

namespace H2Path.Model.ResearchQuestion

/-- Complete a slow law by the original product Haar field and a common zero clock. -/
def initialFullLaw {n : ℕ} (μ : ProbabilityMeasure (State n)) : ProbabilityMeasure (Sample n) :=
  ⟨(μ : Measure (State n)).prod ((fieldHaar n).prod (Measure.dirac (0 : ℝ))), inferInstance⟩

theorem initialFullLaw_integral {n : ℕ} (μ : ProbabilityMeasure (State n))
    (f : State n → ℝ) (_hf : Measurable f) :
    (∫ w, f w.1 ∂(initialFullLaw μ : Measure (Sample n))) = ∫ z, f z ∂(μ : Measure (State n)) := by
  unfold initialFullLaw
  simp [integral_fun_fst]

private def initialBox {n : ℕ} (a b : Field n) : Set (Field n) :=
  Set.pi univ (fun i => Set.pi univ (fun d => Ico (a i d) (b i d)))

private theorem initialBox_mass {n : ℕ} (a b : Field n)
    (hab : ∀ i d, 0 ≤ a i d ∧ a i d ≤ b i d ∧ b i d ≤ 1) :
    fieldHaar n (initialBox a b) = ∏ i, ∏ d, ENNReal.ofReal (b i d-a i d) := by
  have hc (i d) : coordinateHaar (Ico (a i d) (b i d)) = ENNReal.ofReal (b i d-a i d) := by
    rw [coordinateHaar, Measure.restrict_apply measurableSet_Ico, unitInterval, inter_eq_left.mpr
      (Ico_subset_Ico (hab i d).1 (hab i d).2.2), Real.volume_Ico]
  simp [initialBox, fieldHaar, Measure.pi_pi, hc]

theorem initialFullLaw_fields {n : ℕ} (ω : ℝ) (μ : ProbabilityMeasure (State n))
    (hz : ∀ᵐ z ∂(μ : Measure (State n)), totalEnergy ω z = size n) :
    (∀ᵐ w ∂(initialFullLaw μ : Measure (Sample n)), totalEnergy ω w.1 = size n ∧ w.2.2 ∈ unitInterval) ∧
      fastInFundamentalDomain (initialFullLaw μ : Measure (Sample n)) ∧
      independentHaarRectangles (initialFullLaw μ : Measure (Sample n)) := by
  let clock := Measure.dirac (0 : ℝ)
  let ν := (fieldHaar n).prod clock
  let m := (μ : Measure (State n)).prod ν
  change (∀ᵐ w ∂m, _ ∧ _) ∧ fastInFundamentalDomain m ∧ independentHaarRectangles m
  have hc : ∀ᵐ s ∂clock, s ∈ unitInterval := by simp [clock,ae_dirac_eq,unitInterval]
  have hcs : ∀ᵐ p : Field n × ℝ ∂ν, p.2 ∈ unitInterval :=
    Measure.quasiMeasurePreserving_snd.ae hc
  have hclock : ∀ᵐ w ∂m, w.2.2 ∈ unitInterval := Measure.quasiMeasurePreserving_snd.ae hcs
  have hs : ∀ᵐ w ∂m, totalEnergy ω w.1 = size n := Measure.quasiMeasurePreserving_fst.ae hz
  refine ⟨hs.and hclock, ?_, ?_⟩
  · let box := initialBox (n:=n) (fun _ _ => 0) (fun _ _ => 1)
    have hm : MeasurableSet box := MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Ico
    have hb : ∀ᵐ y ∂fieldHaar n, y ∈ box := by
      apply (ae_mem_iff_measure_eq hm.nullMeasurableSet).mpr
      rw [initialBox_mass (n:=n) (fun _ _ => 0) (fun _ _ => 1) (by intros; norm_num)]; simp
    have hbx : ∀ᵐ p : Field n × ℝ ∂ν, p.1 ∈ box := Measure.quasiMeasurePreserving_fst.ae hb
    have haw : ∀ᵐ w ∂m, w.2.1 ∈ box := Measure.quasiMeasurePreserving_snd.ae hbx
    filter_upwards [haw] with w hw
    simpa only [box,initialBox,mem_univ_pi,unitInterval] using hw
  · intro A _ a b hab
    have H : {w : Sample n | w.1 ∈ A ∧ ∀ i d, w.2.1 i d ∈ Ico (a i d) (b i d)} =
        A ×ˢ ((initialBox a b) ×ˢ (univ : Set ℝ)) := by
      ext w
      simp [initialBox]
    have H' : {w : Sample n | w.1 ∈ A} = A ×ˢ (univ : Set (Field n × ℝ)) := by ext; simp
    rw [H,H']
    simp [m,ν,clock,Measure.prod_prod,initialBox_mass a b hab]

end H2Path.Model.ResearchQuestion

