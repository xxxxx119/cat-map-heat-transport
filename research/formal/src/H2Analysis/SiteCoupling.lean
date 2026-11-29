import H2Analysis.KernelMarginal

noncomputable section
open MeasureTheory
open scoped ProbabilityTheory ENNReal BigOperators

namespace H2Path.Model

/-- Take independent copies of one coupling of a site and its entire driver, then group
the site coordinates into the fast field and the drivers into the driver field. -/
def iidSiteCoupling {D : Type*} [MeasurableSpace D] (n : ℕ)
    (ν : ProbabilityMeasure (Plane × D)) : ProbabilityMeasure (Field n × (Site n → D)) :=
  ProbabilityMeasure.map
    (⟨Measure.pi (fun _ : Site n => (ν : Measure (Plane × D))), inferInstance⟩ :
      ProbabilityMeasure (Site n → Plane × D))
    (MeasurableEquiv.arrowProdEquivProdArrow Plane D (Site n))

theorem iidSiteCoupling_fst {D : Type*} [MeasurableSpace D] (n : ℕ)
    (ν : ProbabilityMeasure (Plane × D)) :
    (iidSiteCoupling n ν : Measure (Field n × (Site n → D))).fst =
      Measure.pi (fun _ : Site n => (ν : Measure (Plane × D)).fst) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow Plane D (Site n)
  change ((Measure.pi (fun _ : Site n => (ν : Measure (Plane × D)))).map e).map Prod.fst = _
  rw [Measure.map_map measurable_fst e.measurable]
  exact Measure.pi_map_pi (fun _ => measurable_fst.aemeasurable)

theorem iidSiteCoupling_snd {D : Type*} [MeasurableSpace D] (n : ℕ)
    (ν : ProbabilityMeasure (Plane × D)) :
    (iidSiteCoupling n ν : Measure (Field n × (Site n → D))).snd =
      Measure.pi (fun _ : Site n => (ν : Measure (Plane × D)).snd) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow Plane D (Site n)
  change ((Measure.pi (fun _ : Site n => (ν : Measure (Plane × D)))).map e).map Prod.snd = _
  rw [Measure.map_map measurable_snd e.measurable]
  exact Measure.pi_map_pi (fun _ => measurable_snd.aemeasurable)

theorem iidSiteCoupling_site {D : Type*} [MeasurableSpace D] (n : ℕ)
    (ν : ProbabilityMeasure (Plane × D)) (i : Site n) :
    (iidSiteCoupling n ν : Measure (Field n × (Site n → D))).map
      (fun p => (p.1 i, p.2 i)) = ν := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow Plane D (Site n)
  have hp : Measurable (fun p : Field n × (Site n → D) => (p.1 i, p.2 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  change ((Measure.pi (fun _ : Site n => (ν : Measure (Plane × D)))).map e).map
    (fun p : Field n × (Site n → D) => (p.1 i, p.2 i)) = _
  rw [Measure.map_map hp e.measurable]
  exact (measurePreserving_eval (fun _ : Site n => (ν : Measure (Plane × D))) i).map_eq

/-- A single supplied site coupling with Haar initial coordinate suffices to construct
the whole-field and original-sample joint law, preserving the common clock. -/
theorem legalInitial_lift_siteCoupling {ω : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (h : legalInitial ω laws ρ) (n : ℕ) {D : Type*} [MeasurableSpace D]
    [StandardBorelSpace D] [Nonempty D] (ν : ProbabilityMeasure (Plane × D))
    (hν : (ν : Measure (Plane × D)).fst = Measure.pi (fun _ : Fin 2 => coordinateHaar)) :
    ∃ κ : ProbabilityMeasure (Sample n × (Site n → D)),
      (κ : Measure (Sample n × (Site n → D))).map Prod.fst = laws n ∧
      (κ : Measure (Sample n × (Site n → D))).map (fun x => (x.1.2.1, x.2)) = iidSiteCoupling n ν ∧
      (κ : Measure (Sample n × (Site n → D))).map (fun x => (x.1.1, (x.1.2.1, x.2))) =
        ((laws n : Measure (Sample n)).map Prod.fst).prod (iidSiteCoupling n ν) := by
  apply legalInitial_lift_fastDriverLaw h n
  rw [iidSiteCoupling_fst, hν]
  rfl

/-- After lifting, the expected cost at each site is exactly its one-site expectation.
The cost may depend on the entire fast point and driver path. -/
theorem lifted_site_cost {D : Type*} [MeasurableSpace D] {n : ℕ}
    (ν : ProbabilityMeasure (Plane × D)) (κ : ProbabilityMeasure (Sample n × (Site n → D)))
    (hκ : (κ : Measure (Sample n × (Site n → D))).map (fun x => (x.1.2.1, x.2)) = iidSiteCoupling n ν)
    (F : Plane × D → ℝ≥0∞) (hF : Measurable F) (i : Site n) :
    (∫⁻ x, F (x.1.2.1 i, x.2 i) ∂(κ : Measure (Sample n × (Site n → D)))) =
      ∫⁻ u, F u ∂(ν : Measure (Plane × D)) := by
  let p := fun x : Sample n × (Site n → D) => (x.1.2.1, x.2)
  let e := fun u : Field n × (Site n → D) => (u.1 i, u.2 i)
  have hp : Measurable p := measurable_fst.snd.fst.prodMk measurable_snd
  have he : Measurable e := ((measurable_pi_apply i).comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd)
  have hmap : (κ : Measure (Sample n × (Site n → D))).map (e ∘ p) = ν := by
    rw [← Measure.map_map he hp, show (κ : Measure _).map p = _ from hκ]
    exact iidSiteCoupling_site n ν i
  rw [← hmap, lintegral_map hF (he.comp hp)]
  rfl

/-- The site average carries the one-site bound without a factor growing with the number
of sites. The identity also holds when the common cost has infinite expectation. -/
theorem lifted_average_site_cost {D : Type*} [MeasurableSpace D] {n : ℕ}
    (ν : ProbabilityMeasure (Plane × D)) (κ : ProbabilityMeasure (Sample n × (Site n → D)))
    (hκ : (κ : Measure (Sample n × (Site n → D))).map (fun x => (x.1.2.1, x.2)) = iidSiteCoupling n ν)
    (F : Plane × D → ℝ≥0∞) (hF : Measurable F) :
    (∑ i : Site n, ∫⁻ x, F (x.1.2.1 i, x.2 i) ∂(κ : Measure (Sample n × (Site n → D)))) /
      (n+3 : ℕ) = ∫⁻ u, F u ∂(ν : Measure (Plane × D)) := by
  simp_rw [lifted_site_cost ν κ hκ F hF]
  simp only [Finset.sum_const, Finset.card_univ, Site, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_comm]
  apply ENNReal.mul_div_cancel_right
  · exact_mod_cast (by omega : n+3 ≠ 0)
  · exact ENNReal.natCast_ne_top _

end H2Path.Model
