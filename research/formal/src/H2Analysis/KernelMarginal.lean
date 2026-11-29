import H2Analysis.KernelSupply
import H2Analysis.Marginal

noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal ProbabilityTheory

namespace H2Path.Model

/-- Exact joint law of the slow initial state and the coupled fast field with its driver.
This factorization follows from the original legal law and from conditioning only on the
fast field. The clock remains in the full sample carried by the joint extension. -/
theorem legalInitial_slow_fastDriver_marginal {ω : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (h : legalInitial ω laws ρ) (n : ℕ) {D : Type*} [MeasurableSpace D]
    (K : Kernel (Field n) D) [IsMarkovKernel K] :
    (fastDriverJoint (laws n) K : Measure (Sample n × D)).map
      (fun x => (x.1.1, (x.1.2.1, x.2))) =
      ((laws n : Measure (Sample n)).map Prod.fst).prod (fieldHaar n ⊗ₘ K) := by
  classical
  let μ := (laws n : Measure (Sample n))
  let sf (w : Sample n) := (w.1, w.2.1)
  let p (x : Sample n × D) := (x.1.1, (x.1.2.1, x.2))
  have hsf : Measurable sf := measurable_fst.prodMk measurable_snd.fst
  have hp : Measurable p := measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd)
  apply Measure.ext_prod
  intro A B hA hB
  let F (y : Field n) := K y (Prod.mk y ⁻¹' B)
  let G (u : State n × Field n) := if u.1 ∈ A then F u.2 else 0
  have hG : Measurable G :=
    Measurable.ite (measurable_fst hA) ((Kernel.measurable_kernel_prodMk_left hB).comp measurable_snd)
      measurable_const
  rw [Measure.map_apply hp (hA.prod hB), Measure.prod_prod]
  calc
    _ = ∫⁻ w, G (sf w) ∂μ := by
      rw [show (fastDriverJoint (laws n) K : Measure (Sample n × D)) =
        μ ⊗ₘ K.comap (fun w : Sample n => w.2.1) measurable_snd.fst from rfl,
        Measure.compProd_apply ((hA.prod hB).preimage hp)]
      apply lintegral_congr
      intro w
      rw [Kernel.comap_apply]
      by_cases hw : w.1 ∈ A
      · have he : Prod.mk w ⁻¹' (p ⁻¹' (A ×ˢ B)) = Prod.mk w.2.1 ⁻¹' B := by
          ext d
          simp [p, hw]
        rw [he]
        simp [G, sf, F, hw]
      · have he : Prod.mk w ⁻¹' (p ⁻¹' (A ×ˢ B)) = ∅ := by
          ext d
          simp [p, hw]
        rw [he]
        simp [G, sf, hw]
    _ = ∫⁻ u, G u ∂(μ.map sf) := (lintegral_map hG hsf).symm
    _ = ∫⁻ u, G u ∂(μ.map Prod.fst).prod (fieldHaar n) := by
      rw [show μ.map sf = (μ.map Prod.fst).prod (fieldHaar n) from legalInitial_slow_fast_marginal h n]
    _ = _ := by
      rw [lintegral_prod _ hG.aemeasurable]
      have he (z : State n) :
          (∫⁻ y, G (z,y) ∂fieldHaar n) = A.indicator (fun _ => (fieldHaar n ⊗ₘ K) B) z := by
        by_cases hz : z ∈ A
        · simp [G, hz, F, Measure.compProd_apply hB]
        · simp [G, hz]
      simp_rw [he]
      rw [lintegral_indicator_const hA, mul_comm]

/-- Glue an input fast/driver coupling with Haar first marginal, preserving its whole joint
law and giving independence of its two coordinates together from the original slow state. -/
theorem legalInitial_lift_fastDriverLaw {ω : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (h : legalInitial ω laws ρ) (n : ℕ) {D : Type*} [MeasurableSpace D]
    [StandardBorelSpace D] [Nonempty D] (ν : ProbabilityMeasure (Field n × D))
    (hν : (ν : Measure (Field n × D)).fst = fieldHaar n) :
    ∃ κ : ProbabilityMeasure (Sample n × D),
      (κ : Measure (Sample n × D)).map Prod.fst = laws n ∧
      (κ : Measure (Sample n × D)).map (fun x => (x.1.2.1, x.2)) = ν ∧
      (κ : Measure (Sample n × D)).map (fun x => (x.1.1, (x.1.2.1, x.2))) =
        ((laws n : Measure (Sample n)).map Prod.fst).prod ν := by
  let K := (ν : Measure (Field n × D)).condKernel
  have hk : fieldHaar n ⊗ₘ K = ν := hν ▸ (Measure.disintegrate _ K)
  refine ⟨fastDriverJoint (laws n) K, fastDriverJoint_original _ _, ?_, ?_⟩
  · rw [fastDriverJoint_fastDriver, legalInitial_fast_marginal h n, hk]
  · rw [legalInitial_slow_fastDriver_marginal h n, hk]

end H2Path.Model
