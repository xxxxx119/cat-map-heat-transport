import InitialKinetic
import InitialProduct
import InitialSigns

noncomputable section
open Set MeasureTheory
namespace H2Path.Model.ResearchQuestion

def signedKineticState {n} (e : Site n → ℝ) (s : InitialComponent n → Bool) : State n :=
  kineticShellState e (fun k => initialBit (s k))

theorem signedKineticState_measurable {n} (e : Site n → ℝ) : Measurable (signedKineticState e) :=
  measurable_of_finite _

def kineticSlowLaw {n} (e : Site n → ℝ) : ProbabilityMeasure (State n) :=
  ⟨(initialSignLaw ((n+3)*2)).map (signedKineticState e),
   (Measure.isProbabilityMeasure_map_iff (signedKineticState_measurable e).aemeasurable).mpr inferInstance⟩

theorem kineticSlowLaw_integral {n} (e : Site n → ℝ) (f : State n → ℝ) (hf : Measurable f) :
    (∫ z, f z ∂(kineticSlowLaw e : Measure (State n))) =
      ∫ s, f (signedKineticState e s) ∂initialSignLaw ((n+3)*2) :=
  integral_map (signedKineticState_measurable e).aemeasurable hf.aestronglyMeasurable

theorem signedKinetic_energyAt {n} (ω : ℝ) {e : Site n → ℝ} (h : ∀ i, 0 ≤ e i)
    (s : InitialComponent n → Bool) (i : Site n) : energyAt ω (signedKineticState e s) i = e i :=
  kineticShell_energyAt ω h (fun k => initialBit_sq (s k)) i

theorem kineticSlowLaw_shell {n} (ω : ℝ) {e : Site n → ℝ} (he : ∀ i, 0 ≤ e i)
    (hN : ∑ i, e i = size n) : ∀ᵐ z ∂(kineticSlowLaw e : Measure (State n)),
      totalEnergy ω z = size n := by
  have hm : Measurable (totalEnergy (n:=n) ω) := by unfold totalEnergy energyAt; fun_prop
  exact (ae_map_iff (signedKineticState_measurable e).aemeasurable (measurableSet_eq_fun hm measurable_const)).mpr
    (ae_of_all _ fun s => by simpa only [totalEnergy,signedKinetic_energyAt ω he] using hN)

theorem kineticLaw_formula {n} (e : Site n → ℝ) (f : State n → ℝ) (hf : Measurable f) :
    (∫ w, f w.1 ∂(initialFullLaw (kineticSlowLaw e) : Measure (Sample n))) =
      ∫ s, f (signedKineticState e s) ∂initialSignLaw ((n+3)*2) :=
  (initialFullLaw_integral _ f hf).trans (kineticSlowLaw_integral e f hf)

theorem kineticLaw_mean {n} (ω : ℝ) {e : Site n → ℝ} (he : ∀ i, 0 ≤ e i) (φ : ℝ → ℝ) :
    initialMean ω (initialFullLaw (kineticSlowLaw e) : Measure (Sample n)) φ =
      (∑ i : Site n, e i * φ ((i.val:ℝ)/size n))/size n := by
  unfold initialMean
  rw [kineticLaw_formula e (fun z => observe ω z φ) (by unfold observe energyAt; fun_prop)]
  simp [observe,signedKinetic_energyAt ω he]

theorem kineticLaw_var {n} (ω : ℝ) {e : Site n → ℝ} (he : ∀ i, 0 ≤ e i) (φ : ℝ → ℝ) :
    initialVar ω (initialFullLaw (kineticSlowLaw e) : Measure (Sample n)) φ = 0 := by
  unfold initialVar
  rw [kineticLaw_mean ω he φ,kineticLaw_formula e
    (fun z => (observe ω z φ - (∑ i : Site n, e i * φ ((i.val:ℝ)/size n))/size n)^2)
    (by unfold observe energyAt; fun_prop)]
  simp [observe,signedKinetic_energyAt ω he]

theorem kineticLaw_fourth {n} {ω M : ℝ} {e : Site n → ℝ} (he : ∀ i, 0 ≤ e i)
    (hM : 0 ≤ M) (hle : ∀ i, e i ≤ M) (a : State n)
    (ha : ∀ z, (linearEval a z)^2 ≤ 2*totalEnergy ω z) :
    (∫ w, |linearEval a w.1|^4 ∂(initialFullLaw (kineticSlowLaw e) : Measure (Sample n))) ≤ 3*M^2 := by
  rw [kineticLaw_formula e (fun z => |linearEval a z|^4) (by unfold linearEval; fun_prop)]
  simp only [signedKineticState,kineticShell_linearEval]
  apply (initialSign_fourth (kineticCoeff e a)).trans
  have h := kineticCoeff_sq_bound e he hM hle a ha
  have h0 : 0 ≤ ∑ k, (kineticCoeff e a k)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h 2) (by norm_num)

end H2Path.Model.ResearchQuestion
