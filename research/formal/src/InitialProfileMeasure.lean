import H2Analysis.OrbitCovariance

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators
namespace H2Path.Model.ResearchQuestion

def initialProfileMeasure : Measure ℝ :=
  ENNReal.ofReal (1/2) • volume.restrict (Ico 0 1) + volume.restrict (Ico 0 (1/2))

private theorem profile_half_sub : Ico (0:ℝ) (1/2) ⊆ Ico 0 1 :=
  Ico_subset_Ico_right (by norm_num)

def initialProfile : ProbabilityMeasure ℝ :=
  ⟨initialProfileMeasure, ⟨by
    simp only [initialProfileMeasure,add_apply,smul_apply,smul_eq_mul,
      Measure.restrict_apply_univ,Real.volume_Ico,sub_zero,ENNReal.ofReal_one,mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num⟩⟩

theorem initialProfile_unit : (initialProfile : Measure ℝ) unitInterval = 1 := by
  change initialProfileMeasure (Ico 0 1) = 1
  simp only [initialProfileMeasure,add_apply,smul_apply,smul_eq_mul,
    Measure.restrict_apply measurableSet_Ico,inter_self,inter_eq_right.mpr profile_half_sub,
    Real.volume_Ico,sub_zero,ENNReal.ofReal_one,mul_one,
    ← ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)]
  norm_num

theorem initialProfile_left : (initialProfile : Measure ℝ) (Ico 0 (1/2)) = 3/4 := by
  change initialProfileMeasure (Ico 0 (1/2)) = 3/4
  simp only [initialProfileMeasure,add_apply,smul_apply,smul_eq_mul,
    Measure.restrict_apply measurableSet_Ico,inter_self,inter_eq_left.mpr profile_half_sub,
    Real.volume_Ico,sub_zero,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2),
    ← ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1/2*(1/2)) (by norm_num : (0:ℝ) ≤ 1/2)]
  norm_num
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

def initialProfileCell (n : ℕ) (i : Site n) : Set ℝ :=
  Ico ((i.val:ℝ)/size n) (((i.val:ℝ)+1)/size n)

def initialProfileEnergy (n : ℕ) (i : Site n) : ℝ :=
  size n * (initialProfile : Measure ℝ).real (initialProfileCell n i)

theorem initialProfileEnergy_nonneg (n : ℕ) (i : Site n) : 0 ≤ initialProfileEnergy n i :=
  mul_nonneg (by unfold size; positivity) ENNReal.toReal_nonneg

theorem initialProfileEnergy_le (n : ℕ) (i : Site n) : initialProfileEnergy n i ≤ 2 := by
  let s := initialProfileCell n i
  have hN : 0 < size n := by unfold size; positivity
  have hv : volume s = ENNReal.ofReal (1/size n) := by
    unfold s initialProfileCell
    rw [Real.volume_Ico]
    congr 1
    ring
  have hbound : (initialProfile : Measure ℝ) s ≤ ENNReal.ofReal (2/size n) := by
    change initialProfileMeasure s ≤ _
    calc initialProfileMeasure s ≤ volume s + volume s := by
          unfold initialProfileMeasure
          rw [add_apply,smul_apply,smul_eq_mul]
          apply add_le_add _ (Measure.restrict_le_self _)
          calc _ ≤ 1 * volume s := mul_le_mul' (by norm_num) (Measure.restrict_le_self _)
               _ = _ := one_mul _
         _ = _ := by rw [hv,← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  change size n * ((initialProfile : Measure ℝ) s).toReal ≤ 2
  calc _ ≤ size n * (2 / size n) := mul_le_mul_of_nonneg_left h hN.le
       _ = _ := by field_simp

end H2Path.Model.ResearchQuestion
