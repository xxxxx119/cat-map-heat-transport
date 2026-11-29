import ProductConditionalFormula

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace H2Path.Model.ResearchQuestion

private theorem hasDerivAt_of_window_primitive {τ r : ℝ} {u g : ℝ → ℝ} {A : ℝ}
    (h : ∀ t ∈ Icc 0 τ, u t = A + ∫ q in Icc 0 t, g q) (hg : ContinuousOn g (Icc 0 τ))
    (hr : r ∈ Ioo 0 τ) : HasDerivAt u (g r) r := by
  have hm := Icc_mem_nhds hr.1 hr.2
  have hg' : ContinuousOn g (Ioo 0 τ) := hg.mono Ioo_subset_Icc_self
  have hi := (hg.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le (μ:=volume)
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hg' r hr) ((hg r ⟨hr.1.le,hr.2.le⟩).continuousAt hm)
  apply (hd.const_add A).congr_of_eventuallyEq
  filter_upwards [hm] with q hq
  rw [h q hq,intervalIntegral.integral_of_le hq.1,integral_Icc_eq_integral_Ioc]

/-- Product rule for a finite sum of expectations of fixed observables, starting from
their integrated Dynkin formulas. Only the identified total drift must be continuous. -/
theorem finite_weighted_primitive {ι : Type*} [Fintype ι] {τ t : ℝ}
    (U G c dc : ℝ → ι → ℝ) (q : ℝ → ℝ) (A : ι → ℝ)
    (hU : ∀ i, ContinuousOn (fun r => U r i) (Icc 0 τ))
    (hG : ∀ i, ContinuousOn (fun r => G r i) (Icc 0 τ))
    (hUG : ∀ i r, r ∈ Icc 0 τ → U r i = A i + ∫ x in Icc 0 r, G x i)
    (hc : ∀ i r, HasDerivAt (fun v => c v i) (dc r i) r)
    (hq : ContinuousOn q (Icc 0 τ))
    (hres : ∀ r ∈ Icc 0 τ, ∑ i, (dc r i * U r i + c r i * G r i) = q r)
    (ht : t ∈ Icc 0 τ) :
    (∑ i, c t i * U t i) - (∑ i, c 0 i * U 0 i) = ∫ r in Icc 0 t, q r := by
  have cont : ContinuousOn (fun r => ∑ i, c r i * U r i) (Icc 0 τ) :=
    continuousOn_finsetSum _ fun i _ => (continuous_iff_continuousAt.mpr
      (fun r => (hc i r).continuousAt)).continuousOn.mul (hU i)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht.1]
  apply Eq.symm
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
    (cont.mono (Icc_subset_Icc_right ht.2))
  · intro r hr
    have hrτ : r ∈ Ioo 0 τ := ⟨hr.1,hr.2.trans_le ht.2⟩
    rw [←hres r ⟨hrτ.1.le,hrτ.2.le⟩]
    exact (HasDerivAt.fun_sum (fun i _ => (hc i r).mul
      (hasDerivAt_of_window_primitive (hUG i) (hG i) hrτ))).hasDerivWithinAt
  · exact (hq.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1

def weightedHeatValue {n} {ι : Type*} [Fintype ι] (B : ι → BilinearForm n)
    (c : ℝ → ι → ℝ) (r : ℝ) (x : State n) : ℝ := ∑ i, c r i * quadraticValue (B i) x

def weightedHeatBracket {n} {ι : Type*} [Fintype ι] (B : ι → BilinearForm n)
    (c : ℝ → ι → ℝ) (r : ℝ) (x : State n) : ℝ :=
  ∑ i, ∑ j, c r i * c r j * quadraticBracket (B i) (B j) x

theorem heat_mean_finset {n} {ω : ℝ} (hω : 0 < ω) (ε : ℝ) (z : State n)
    {τ r : ℝ} (hτ : 0 ≤ τ) (hr : r ∈ Icc 0 τ) {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (f : ι → State n → ℝ) (hf : ∀ i, Continuous (f i)) :
    (∫ b, ∑ i, a i * f i (drivenPath ω ε z τ hτ r b) ∂siteWienerLaw n) =
      ∑ i, a i * ∫ b, f i (drivenPath ω ε z τ hτ r b) ∂siteWienerLaw n := by
  rw [integral_finsetSum _ (fun i _ => ((reference_observable_integral hω ε z hτ (hf i)).1 r hr).const_mul _)]
  simp only [integral_const_mul]

/-- Weak Dynkin for deterministic time-dependent coefficients of finitely many fixed
observables, evaluated on the original fixed-horizon path. -/
theorem heat_weighted_dynkin {n} {ω : ℝ} (hω : 0 < ω) (ε : ℝ) (z : State n)
    {τ : ℝ} (hτ : 0 ≤ τ) {ι : Type*} [Fintype ι] (U G : ι → State n → ℝ)
    (hU : ∀ i, Continuous (U i)) (hG : ∀ i, Continuous (G i))
    (hUG : ∀ i r, r ∈ Icc 0 τ →
      (∫ b, U i (drivenPath ω ε z τ hτ r b) ∂siteWienerLaw n) =
        U i z + ∫ v in Icc 0 r, ∫ b, G i (drivenPath ω ε z τ hτ v b) ∂siteWienerLaw n)
    (c dc : ℝ → ι → ℝ) (hc : ∀ i r, HasDerivAt (fun v => c v i) (dc r i) r)
    (q : ℝ → State n → ℝ)
    (hq : ContinuousOn (fun r => ∫ b, q r (drivenPath ω ε z τ hτ r b) ∂siteWienerLaw n) (Icc 0 τ))
    (cancel : ∀ r ∈ Icc 0 τ, ∀ x, ∑ i, (dc r i * U i x + c r i * G i x) = q r x)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    (∫ b, ∑ i, c t i * U i (drivenPath ω ε z τ hτ t b) ∂siteWienerLaw n) - (∑ i, c 0 i * U i z) =
      ∫ r in Icc 0 t, ∫ b, q r (drivenPath ω ε z τ hτ r b) ∂siteWienerLaw n := by
  let mean (f : State n → ℝ) (r : ℝ) := ∫ b, f (drivenPath ω ε z τ hτ r b) ∂siteWienerLaw n
  have hres (r : ℝ) (hr : r ∈ Icc 0 τ) :
      ∑ i, (dc r i * mean (U i) r + c r i * mean (G i) r) = mean (q r) r := by
    simp only [Finset.sum_add_distrib,mean,← heat_mean_finset hω ε z hτ hr (dc r) U hU,
      ← heat_mean_finset hω ε z hτ hr (c r) G hG]
    rw [← integral_add (integrable_finsetSum _ fun i _ => ((reference_observable_integral hω ε z hτ (hU i)).1 _ hr).const_mul _)
      (integrable_finsetSum _ fun i _ => ((reference_observable_integral hω ε z hτ (hG i)).1 _ hr).const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun b => by simpa only [Finset.sum_add_distrib] using cancel r hr (drivenPath ω ε z τ hτ r b))
  have H := finite_weighted_primitive (fun r i => mean (U i) r) (fun r i => mean (G i) r)
    c dc (fun r => mean (q r) r) (fun i => U i z)
    (fun i => (reference_observable_integral hω ε z hτ (hU i)).2)
    (fun i => (reference_observable_integral hω ε z hτ (hG i)).2) hUG hc hq hres ht
  rw [heat_mean_finset hω ε z hτ ht (c t) U hU]
  simpa only [mean,drivenPath,referenceState_initial,integral_const,probReal_univ,one_smul] using H

end H2Path.Model.ResearchQuestion
