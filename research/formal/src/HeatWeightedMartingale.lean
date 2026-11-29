import HeatWeightedCost
import ProductConditionalSquareKernel

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace H2Path.Model.ResearchQuestion

theorem heat_fixed_martingale {n} {ι : Type*} [Fintype ι] {ω : ℝ} (hω : 0 < ω)
    {e : ℝ≥0} (he : 0 < e) (z : State n) (B : ι → BilinearForm n) (hB : ∀ i x y, B i x y = B i y x)
    (c dc : ℝ → ι → ℝ) (hc : ∀ i r, HasDerivAt (fun v => c v i) (dc r i) r)
    {τ : ℝ} (hτ : 0 ≤ τ) (cancel : ∀ r ∈ Icc 0 τ, ∀ x, ∑ i,
      (dc r i * quadraticValue (B i) x + c r i * quadraticGenerator ω (B i) x) = 0) :
    Martingale (fun (t : Icc (0:ℝ) τ) (b : WienerField n) => weightedHeatValue B c t
      (drivenPath ω e z τ hτ t b)) (referenceWindowFiltration n e τ) (siteWienerLaw n) := by
  let V (r : ℝ) := weightedHeatValue B c r
  let M (r : Icc (0:ℝ) τ) := fun b => V r (drivenPath ω e z τ hτ r b)
  have sm (r : Icc (0:ℝ) τ) : StronglyMeasurable[referenceWindowFiltration n e τ r] (M r) :=
    ((continuous_weightedHeatValue B c r).measurable.comp (measurable_drivenPath_from_history
      ω e ⟨r,r.2.1⟩ (measurable_const (a:=z)) (W:=id) (measurable_stoppedWienerField_physical n e ⟨r,r.2.1⟩)
      hτ r.2 le_rfl)).stronglyMeasurable
  have mi (r : Icc (0:ℝ) τ) : Integrable (M r) (siteWienerLaw n) :=
    (reference_observable_integral hω e z hτ (continuous_weightedHeatValue B c r)).1 r r.2
  refine ⟨sm,?_⟩
  intro s t hst
  let S : ℝ≥0 := ⟨s,s.2.1⟩
  let d := t.val-s.val
  have hd : 0 ≤ d := sub_nonneg.mpr hst
  have e0 : s.val+0=s := add_zero _
  have ed : s.val+d=t := by dsimp [d]; ring
  let K (p : State n × WienerField n) := V t (drivenPath ω e p.1 d hd d p.2) - V s p.1
  have mK : Measurable K := ((continuous_weightedHeatValue B c t).comp
    (continuous_drivenPath_joint_at_time ω e hd d ⟨hd,le_rfl⟩)).measurable.sub
    ((continuous_weightedHeatValue B c s).measurable.comp measurable_fst)
  have center (x : State n) : (∫ b, K (x,b) ∂siteWienerLaw n) = 0 := by
    let C (r : ℝ) := c (s.val+r)
    let D (r : ℝ) := dc (s.val+r)
    have der (i : ι) (r : ℝ) : HasDerivAt (fun v => C v i) (D r i) r := by
      simpa only [C,D,Function.comp_def,mul_one] using (hc i (s.val+r)).comp r ((hasDerivAt_id r).const_add s.val)
    have can (r : ℝ) (hr : r ∈ Icc 0 d) := cancel (s.val+r)
      ⟨add_nonneg s.2.1 hr.1,(add_le_add_right hr.2 s.val).trans (ed ▸ t.2.2)⟩
    have H := heat_first_mean (ε:=(e:ℝ)) hω (by exact_mod_cast he) x B hB C D der hd can ⟨hd,le_rfl⟩
    change (∫ b, V t (drivenPath ω e x d hd d b) - V s x ∂siteWienerLaw n) = 0
    rw [integral_sub ((reference_observable_integral hω e x hd (continuous_weightedHeatValue B c t)).1 d ⟨hd,le_rfl⟩)
      (integrable_const (V s x)),integral_const,probReal_univ,one_smul]
    apply sub_eq_zero.mpr
    simpa only [V,weightedHeatValue,C,ed,e0] using H
  have restart (b : WienerField n) : (M t-M s) b =
      K (drivenPath ω e z τ hτ S b,futureWienerField (S/e) b) := by
    have H := drivenPath_restart_window ω e S z hτ hd (ed ▸ t.2.2) b (show d ∈ Icc 0 d from ⟨hd,le_rfl⟩)
    change drivenPath ω e z τ hτ (s.val+d) b = _ at H
    rw [ed] at H
    exact congrArg (fun y => V t y - M s b) H
  have h := condExp_restart_cost ω e S z hτ s.2.2 mK center ((mi t).sub (mi s)) restart
  have heq := equal_condExp_of_sub_zero (mi t) (mi s) h
  change (siteWienerLaw n)[M t | referenceWindowFiltration n e τ s] =ᵐ[siteWienerLaw n] M s
  exact heq.trans (Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable
    ((referenceWindowFiltration n e τ).le s) (sm s) (mi s)))

theorem heat_slow_martingale {n} {ι : Type*} [Fintype ι] {ω : ℝ} (hω : 0 < ω)
    {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ)
    {e : ℝ≥0} (he : 0 < e) (B : ι → BilinearForm n) (hB : ∀ i x y, B i x y = B i y x)
    (c dc : ℝ → ι → ℝ) (hc : ∀ i r, HasDerivAt (fun v => c v i) (dc r i) r)
    {τ : ℝ} (hτ : 0 ≤ τ) (cancel : ∀ r ∈ Icc 0 τ, ∀ x, ∑ i,
      (dc r i * quadraticValue (B i) x + c r i * quadraticGenerator ω (B i) x) = 0) :
    Martingale (fun (t : Icc (0:ℝ) τ) (p : State n × WienerField n) => weightedHeatValue B c t
      (drivenPath ω e p.1 τ hτ t p.2)) (jointReferenceWindowFiltration n e τ)
      ((slowLaw laws n).prod (siteWienerLaw n)) := by
  let M (t : Icc (0:ℝ) τ) (p : State n × WienerField n) :=
    weightedHeatValue B c t (drivenPath ω e p.1 τ hτ t p.2)
  have sm (t : Icc (0:ℝ) τ) : StronglyMeasurable[jointReferenceWindowFiltration n e τ t] (M t) := by
    apply Measurable.stronglyMeasurable
    apply (continuous_weightedHeatValue B c t).measurable.comp
    apply measurable_drivenPath_from_history ω e ⟨t,t.2.1⟩ (Z:=Prod.fst) (W:=Prod.snd) measurable_fst _ hτ t.2 le_rfl
    exact (measurable_stoppedWienerField_physical n e ⟨t,t.2.1⟩).comp measurable_snd
  have mi (t : Icc (0:ℝ) τ) : Integrable (M t) ((slowLaw laws n).prod (siteWienerLaw n)) :=
    integrable_slow_stateObservable hω hl e (continuous_weightedHeatValue B c t) hτ t.2
  refine ⟨sm,?_⟩
  intro s t hst
  apply prod_condExp_eq_of_sections ((referenceWindowFiltration n e τ).le s) (mi t) (mi s) (sm s)
  exact fun z => (heat_fixed_martingale hω he z B hB c dc hc hτ cancel).2 s t hst

end H2Path.Model.ResearchQuestion
