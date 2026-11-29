import OscMaxGrid

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace H2Path.Model.ResearchQuestion

private theorem oscDyadic_approx {T : ℝ} (hT : 0 < T) (s : Icc (0:ℝ) T) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m k : ℕ, k ≤ 2^m ∧ dist (oscDyadic hT.le m k) s < δ := by
  have lim := (mesh_tendsto_zero T).comp
    (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℕ) by decide))
  obtain ⟨m,hm⟩ := (lim.eventually_lt_const hδ).exists
  let N : ℕ := 2^m
  let d := mesh T N
  have hd : 0 < d := div_pos hT (by exact_mod_cast (show 0 < N by positivity))
  have hm' : d < δ := hm
  let k := ⌊s.val/d⌋₊
  have e : (N:ℝ)*d = T := mesh_end (by positivity) _
  have hk : k ≤ N := Nat.floor_le_of_le ((div_le_iff₀ hd).2 (s.2.2.trans e.ge))
  have lo : (k:ℝ)*d ≤ s.val := (le_div_iff₀ hd).1 (Nat.floor_le (div_nonneg s.2.1 hd.le))
  have hi : s.val < ((k:ℝ)+1)*d := (div_lt_iff₀ hd).1 (Nat.lt_floor_add_one _)
  refine ⟨m,k,hk,?_⟩
  change |((min k N : ℕ):ℝ) * d - s.val| < δ
  rw [min_eq_left hk,abs_of_nonpos (sub_nonpos.mpr lo)]
  linarith

theorem osc_continuous_max_eq_dyadic {Ω : Type*} {T : ℝ} (hT : 0 ≤ T)
    {M : Icc (0:ℝ) T → Ω → ℝ} (hc : ∀ w, Continuous fun t => M t w) (a : ℝ) :
    {w | ∃ t : Icc (0:ℝ) T, a < |M t w|} = ⋃ m : ℕ, oscGridEvent hT M a m := by
  ext w
  simp only [mem_ofPred_eq,mem_iUnion]
  constructor
  · rintro ⟨t,ht⟩
    rcases hT.eq_or_lt with h0 | hpos
    · have H : t = oscDyadic hT 0 1 := by
        apply Subtype.ext
        rw [show oscDyadic hT 0 1 = ⟨T,hT,le_rfl⟩ from oscDyadic_last hT 0]
        exact le_antisymm t.2.2 (h0.ge.trans t.2.1)
      exact ⟨0,1,le_rfl,H ▸ ht⟩
    · have op : IsOpen {v : Icc (0:ℝ) T | a < |M v w|} := isOpen_lt continuous_const (hc w).abs
      obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds ht)
      obtain ⟨m,k,hk,hclose⟩ := oscDyadic_approx hpos t hδ
      exact ⟨m,k,hk,hsub hclose⟩
  · rintro ⟨m,k,_,hk⟩
    exact ⟨_,hk⟩

theorem measurableSet_continuous_max {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (hT : 0 ≤ T)
    {M : Icc (0:ℝ) T → Ω → ℝ} (hm : ∀ t, Measurable (M t)) (hc : ∀ w, Continuous fun t => M t w) (a : ℝ) :
    MeasurableSet {w | ∃ t : Icc (0:ℝ) T, a < |M t w|} := by
  rw [osc_continuous_max_eq_dyadic hT hc]
  exact MeasurableSet.iUnion (measurableSet_oscGridEvent hT hm a)

/-- Weak maximal probability on an arbitrary fixed physical-time window. It costs the
ordinary terminal second moment and has no dependence on grid size. -/
theorem continuous_martingale_weak_max {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : ℝ} (hT : 0 ≤ T) {ℱ : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω)}
    {M : Icc (0:ℝ) T → Ω → ℝ} (hm : Martingale M ℱ μ)
    (hsq : ∀ t, Integrable (fun w => (M t w)^2) μ) (hc : ∀ w, Continuous fun t => M t w)
    {a : ℝ} (ha : 0 < a) :
    μ {w | ∃ t : Icc (0:ℝ) T, a < |M t w|} ≤ ENNReal.ofReal ((∫ w, (M ⟨T,hT,le_rfl⟩ w)^2 ∂μ) / a^2) := by
  rw [osc_continuous_max_eq_dyadic hT hc,(oscGridEvent_mono hT M a).measure_iUnion]
  exact iSup_le (osc_dyadic_finite_max hT hm hsq ha)

theorem modeErrorEvent_martingale_weak_max {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {T : ℝ} (hT : 0 ≤ T) {ℱ : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω)}
    {f : Ω → ℝ → ℝ} (hm : Martingale (fun (t : Icc (0:ℝ) T) w => f w t) ℱ μ)
    (hsq : ∀ t : Icc (0:ℝ) T, Integrable (fun w => (f w t)^2) μ)
    (hc : ∀ w, Continuous (fun t : Icc (0:ℝ) T => f w t)) {a : ℝ} (ha : 0 < a) :
    μ (modeErrorEvent T a f) ≤ ENNReal.ofReal ((∫ w, (f w T)^2 ∂μ) / a^2) := by
  apply le_trans (measure_mono (t:={w | ∃ t : Icc (0:ℝ) T, a < |f w t|}) ?_)
    (continuous_martingale_weak_max hT hm hsq hc ha)
  exact fun w ⟨t,ht,h⟩ => ⟨⟨t,ht⟩,h⟩

end H2Path.Model.ResearchQuestion
