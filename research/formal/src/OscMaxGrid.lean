import DynkinRiemann
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace H2Path.Model.ResearchQuestion

def oscDyadic {T : ℝ} (hT : 0 ≤ T) (m k : ℕ) : Icc (0:ℝ) T :=
  ⟨((min k (2^m) : ℕ):ℝ)*mesh T (2^m),mesh_mem hT (by positivity) (min_le_right ..)⟩

theorem oscDyadic_mono {T : ℝ} (hT : 0 ≤ T) (m : ℕ) : Monotone (oscDyadic hT m) := by
  intro j k h
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_min_right _ h)) (div_nonneg hT (Nat.cast_nonneg _))

theorem oscDyadic_last {T : ℝ} (hT : 0 ≤ T) (m : ℕ) :
    oscDyadic hT m (2^m) = ⟨T,hT,le_rfl⟩ := by
  apply Subtype.ext
  simpa only [oscDyadic,min_self] using mesh_end (m:=2^m) (by positivity) T

theorem oscDyadic_refine {T : ℝ} (hT : 0 ≤ T) (m k : ℕ) (hk : k ≤ 2^m) :
    oscDyadic hT (m+1) (2*k) = oscDyadic hT m k := by
  have hk' : 2*k ≤ 2^(m+1) := by rw [pow_succ']; exact Nat.mul_le_mul_left _ hk
  apply Subtype.ext
  change ((min (2*k) (2^(m+1)) : ℕ):ℝ)*mesh T (2^(m+1)) = ((min k (2^m) : ℕ):ℝ)*mesh T (2^m)
  rw [min_eq_left hk',min_eq_left hk]
  simp only [mesh,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,pow_succ]
  field_simp

def oscGridEvent {Ω : Type*} {T : ℝ} (hT : 0 ≤ T) (M : Icc (0:ℝ) T → Ω → ℝ)
    (a : ℝ) (m : ℕ) : Set Ω := {w | ∃ k ≤ 2^m, a < |M (oscDyadic hT m k) w|}

theorem oscGridEvent_mono {Ω : Type*} {T : ℝ} (hT : 0 ≤ T) (M : Icc (0:ℝ) T → Ω → ℝ) (a : ℝ) :
    Monotone (oscGridEvent hT M a) := by
  apply monotone_nat_of_le_succ
  rintro m w ⟨k,hk,h⟩
  refine ⟨2*k,?_,?_⟩
  · rw [pow_succ']; exact Nat.mul_le_mul_left _ hk
  · rwa [oscDyadic_refine hT m k hk]

theorem measurableSet_oscGridEvent {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (hT : 0 ≤ T)
    {M : Icc (0:ℝ) T → Ω → ℝ} (hM : ∀ t, Measurable (M t)) (a : ℝ) (m : ℕ) :
    MeasurableSet (oscGridEvent hT M a m) := by
  simp only [oscGridEvent,ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  by_cases hk : k ≤ 2^m
  · simpa only [hk,true_and,Function.comp_def] using (measurableSet_lt (measurable_const (a:=a))
      (continuous_abs.measurable.comp (hM (oscDyadic hT m k))))
  · simp [hk]

theorem osc_dyadic_finite_max {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : ℝ} (hT : 0 ≤ T) {ℱ : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω)}
    {M : Icc (0:ℝ) T → Ω → ℝ} (hm : Martingale M ℱ μ)
    (hsq : ∀ t, Integrable (fun w => (M t w)^2) μ) {a : ℝ} (ha : 0 < a) (m : ℕ) :
    μ (oscGridEvent hT M a m) ≤ ENNReal.ofReal ((∫ w, (M ⟨T,hT,le_rfl⟩ w)^2 ∂μ) / a^2) := by
  let τ := oscDyadic hT m
  let G : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    ⟨fun k => ℱ (τ k), fun _ _ hk => ℱ.mono (oscDyadic_mono hT m hk),fun k => ℱ.le (τ k)⟩
  let X (k : ℕ) (w : Ω) := (M (τ k) w)^2
  have hsub : Submartingale X G μ := by
    refine ⟨fun k => (hm.stronglyAdapted (τ k)).pow _, ?_,fun k => hsq (τ k)⟩
    intro j k hjk
    have cv : ConvexOn ℝ univ (fun x : ℝ => x^2) := (show Even 2 from by decide).convexOn_pow
    have cj := ConvexOn.map_condExp_le_univ (ℱ.le (τ j)) cv (continuous_id.pow 2).lowerSemicontinuous
      (hm.integrable (τ k)) (hsq (τ k))
    filter_upwards [cj,hm.2 (τ j) (τ k) (oscDyadic_mono hT m hjk)] with w hw he
    change ((μ[M (τ k) | ℱ (τ j)]) w)^2 ≤ _ at hw
    rwa [he] at hw
  let d : ℝ≥0 := ⟨a^2,sq_nonneg a⟩
  let N := 2^m
  let E : Set Ω := {w | (d:ℝ) ≤ (Finset.range (N+1)).sup' Finset.nonempty_range_add_one (fun k => X k w)}
  have hmax : (d:ℝ≥0∞)*μ E ≤ ENNReal.ofReal (∫ w in E, X N w ∂μ) :=
    maximal_ineq hsub (fun k w => sq_nonneg _) N
  have incl : oscGridEvent hT M a m ⊆ E := by
    rintro w ⟨k,hk,h⟩
    apply le_trans _ (Finset.le_sup' (f:=fun i => X i w) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
    change a^2 ≤ (M (τ k) w)^2
    simpa only [sq_abs] using pow_le_pow_left₀ ha.le h.le 2
  rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos ha)]
  have de : ENNReal.ofReal (a^2) = (d:ℝ≥0∞) := by
    change ENNReal.ofReal (d:ℝ) = (d:ℝ≥0∞)
    simp
  rw [de,ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast (show d ≠ 0 from ne_of_gt (by exact_mod_cast sq_pos_of_pos ha))))
    (Or.inl ENNReal.coe_ne_top),mul_comm]
  refine (mul_le_mul_of_nonneg_left (measure_mono incl) (by positivity : 0 ≤ (d:ℝ≥0∞))).trans
    (hmax.trans (ENNReal.ofReal_le_ofReal ?_))
  have term := setIntegral_le_integral (s:=E) (hsq (τ N)) (ae_of_all μ fun w => sq_nonneg (M (τ N) w))
  simpa only [X,τ,N,oscDyadic_last] using term

end H2Path.Model.ResearchQuestion
