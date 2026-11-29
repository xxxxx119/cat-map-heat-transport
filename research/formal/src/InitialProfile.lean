import InitialProfileMeasure

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators
namespace H2Path.Model.ResearchQuestion

theorem initialProfile_ne_uniform :
    (initialProfile : Measure ℝ) ≠ volume.restrict unitInterval := by
  intro h
  have hh := congrArg (fun μ : Measure ℝ => (μ (Ico 0 (1/2))).toReal) h
  change ((initialProfile : Measure ℝ) (Ico 0 (1/2))).toReal =
    (volume.restrict unitInterval (Ico 0 (1/2))).toReal at hh
  rw [initialProfile_left,Measure.restrict_apply measurableSet_Ico,
    inter_eq_left.mpr (show Ico (0:ℝ) (1/2) ⊆ unitInterval from Ico_subset_Ico_right (by norm_num)),
    Real.volume_Ico] at hh
  norm_num [ENNReal.toReal_div] at hh

private def profileStep (n : ℕ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Site n, (initialProfileCell n i).indicator (fun _ => φ ((i.val:ℝ)/size n)) x

private theorem integrable_profileTerm (n : ℕ) (i : Site n) (φ : ℝ → ℝ) :
    Integrable ((initialProfileCell n i).indicator (fun _ => φ ((i.val:ℝ)/size n)))
      (initialProfile : Measure ℝ) :=
  (integrable_const _).indicator measurableSet_Ico

private theorem profileStep_integral (n : ℕ) (φ : ℝ → ℝ) :
    (∫ x, profileStep n φ x ∂(initialProfile : Measure ℝ)) =
    (∑ i : Site n, initialProfileEnergy n i * φ ((i.val:ℝ)/size n))/size n := by
  have hN : 0 < size n := by unfold size; positivity
  unfold profileStep
  rw [integral_finsetSum _ (fun i _ => integrable_profileTerm n i φ),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator (show MeasurableSet (initialProfileCell n i) from measurableSet_Ico),
    setIntegral_const,smul_eq_mul]
  unfold initialProfileEnergy
  field_simp

private theorem profileStep_floor (n : ℕ) (φ : ℝ → ℝ) {x : ℝ} (hx : x ∈ unitInterval) :
    profileStep n φ x = φ ((⌊x * size n⌋₊:ℝ)/size n) := by
  have hN : 0 < size n := by unfold size; positivity
  have hxN : 0 ≤ x * size n := mul_nonneg hx.1 hN.le
  have h : ⌊x * size n⌋₊ < n+3 := by
    apply (Nat.floor_lt hxN).2
    have h' : x*size n < size n := (mul_lt_mul_of_pos_right hx.2 hN).trans_eq (one_mul _)
    simpa [size] using h'
  let k : Site n := ⟨⌊x*size n⌋₊,h⟩
  have mem (i : Site n) : x ∈ initialProfileCell n i ↔ ⌊x*size n⌋₊ = i.val := by
    rw [Nat.floor_eq_iff hxN]
    exact and_congr (div_le_iff₀ hN) (lt_div_iff₀ hN)
  unfold profileStep
  rw [Finset.sum_eq_single k]
  · rw [indicator_of_mem ((mem k).2 rfl)]
  · intro i _ hi
    exact indicator_of_notMem (fun h => hi (Fin.ext ((mem i).1 h).symm)) _
  · simp

private theorem profile_ae_unit : ∀ᵐ x ∂(initialProfile : Measure ℝ), x ∈ unitInterval :=
  (mem_ae_iff_prob_eq_one measurableSet_Ico).2 initialProfile_unit

theorem initialProfileEnergy_sum (n : ℕ) : ∑ i : Site n, initialProfileEnergy n i = size n := by
  have hg : (∫ x, profileStep n (fun _ => 1) x ∂(initialProfile : Measure ℝ)) = 1 := by
    calc _ = ∫ _, (1:ℝ) ∂(initialProfile : Measure ℝ) := by
          apply integral_congr_ae
          filter_upwards [profile_ae_unit] with x hx
          exact profileStep_floor n _ hx
         _ = _ := by simp
  rw [profileStep_integral] at hg
  simp only [mul_one] at hg
  exact (div_eq_iff (by unfold size; positivity : size n ≠ 0)).1 hg |>.trans (one_mul _)

private theorem profile_grid_tendsto {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => (⌊x*size n⌋₊:ℝ)/size n) atTop (𝓝 x) := by
  have hn : Tendsto size atTop atTop := Filter.tendsto_atTop_add_const_right atTop (3:ℝ) tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n => 1/size n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
  apply Metric.tendsto_nhds.mpr
  intro e he
  filter_upwards [hinv.eventually_lt_const he] with n hh
  have hN : 0 < size n := by unfold size; positivity
  have hL := (div_le_iff₀ hN).2 (Nat.floor_le (mul_nonneg hx hN.le))
  have hU := Nat.lt_floor_add_one (x*size n)
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hL)]
  apply lt_trans _ hh
  rw [neg_sub,sub_lt_iff_lt_add,← add_div,lt_div_iff₀ hN]
  linarith

theorem initialProfile_mean (φ : ℝ → ℝ) (hφ : Continuous φ) :
    Tendsto (fun n => (∑ i : Site n, initialProfileEnergy n i * φ ((i.val:ℝ)/size n))/size n)
      atTop (𝓝 (∫ u, φ u ∂(initialProfile : Measure ℝ))) := by
  simp_rw [← profileStep_integral]
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn hφ.continuousOn
  apply tendsto_integral_of_dominated_convergence (fun _ => C) _ (integrable_const _) _ _
  · intro n
    exact (integrable_finsetSum _ (fun i _ => integrable_profileTerm n i φ)).aestronglyMeasurable
  · intro n
    filter_upwards [profile_ae_unit] with x hx
    rw [profileStep_floor n φ hx]
    have hN : 0 < size n := by unfold size; positivity
    exact hC _ ⟨by positivity,(div_le_iff₀ hN).2 (by
      have := Nat.floor_le (mul_nonneg hx.1 hN.le)
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.2.le) hN.le])⟩
  · filter_upwards [profile_ae_unit] with x hx
    simpa only [profileStep_floor _ _ hx, Function.comp_def] using
      (hφ.tendsto x).comp (profile_grid_tendsto hx.1)

end H2Path.Model.ResearchQuestion
