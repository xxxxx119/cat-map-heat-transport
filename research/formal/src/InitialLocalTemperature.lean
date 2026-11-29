import InitialProfileMeasure

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace H2Path.Model.ResearchQuestion

private theorem temperatureCell_volume (n : ℕ) (i : Site n) :
    volume (initialProfileCell n i) = ENNReal.ofReal (1 / size n) := by
  rw [initialProfileCell, Real.volume_Ico]
  congr 1
  ring

private theorem temperatureCell_unit (n : ℕ) (i : Site n) :
    initialProfileCell n i ⊆ Ico 0 1 := by
  have hN : 0 < size n := by unfold size; positivity
  have hi : (i.val:ℝ)+1 ≤ size n := by
    unfold size
    exact_mod_cast (show i.val + 1 ≤ n + 3 from i.isLt)
  exact Ico_subset_Ico (by positivity) ((div_le_one hN).mpr hi)

private theorem temperatureCell_energy (n : ℕ) (i : Site n) :
    initialProfileEnergy n i = 1/2 + size n *
      (volume (initialProfileCell n i ∩ Ico 0 (1/2))).toReal := by
  have hN : 0 < size n := by unfold size; positivity
  have hf : volume (initialProfileCell n i ∩ Ico (0:ℝ) (1/2)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := volume (initialProfileCell n i))
    · rw [temperatureCell_volume]; exact ENNReal.ofReal_ne_top
    · exact measure_mono inter_subset_left
  change size n * (initialProfileMeasure (initialProfileCell n i)).toReal = _
  unfold initialProfileMeasure
  rw [add_apply, smul_apply, smul_eq_mul,
    Measure.restrict_apply (show MeasurableSet (initialProfileCell n i) from measurableSet_Ico),
    Measure.restrict_apply (show MeasurableSet (initialProfileCell n i) from measurableSet_Ico),
    inter_eq_left.mpr (temperatureCell_unit n i), temperatureCell_volume]
  rw [ENNReal.toReal_add (by finiteness) hf, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by positivity)]
  field_simp

theorem initialProfileEnergy_le_three_halves (n : ℕ) (i : Site n) :
    initialProfileEnergy n i ≤ 3/2 := by
  have hN : 0 < size n := by unfold size; positivity
  have h : volume (initialProfileCell n i ∩ Ico (0:ℝ) (1/2)) ≤ ENNReal.ofReal (1/size n) := by
    rw [← temperatureCell_volume n i]
    exact measure_mono inter_subset_left
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by positivity)] at ht
  rw [temperatureCell_energy]
  have hh := mul_le_mul_of_nonneg_left ht hN.le
  rw [show size n * (1/size n) = 1 by field_simp] at hh
  linarith

theorem initialProfileEnergy_first (n : ℕ) :
    initialProfileEnergy n 0 = 3/2 := by
  have hN : 0 < size n := by unfold size; positivity
  have hs : initialProfileCell n 0 ⊆ Ico 0 (1/2) := by
    change Ico ((0:ℝ)/size n) ((0+1)/size n) ⊆ _
    apply Ico_subset_Ico
    · simp
    · apply (div_le_iff₀ hN).mpr
      unfold size
      linarith [Nat.cast_nonneg (α:=ℝ) n]
  rw [temperatureCell_energy, inter_eq_left.mpr hs, temperatureCell_volume,
    ENNReal.toReal_ofReal (by positivity)]
  field_simp
  ring

theorem initialProfileEnergy_last (n : ℕ) :
    initialProfileEnergy n (Fin.last (n+2)) = 1/2 := by
  have hN : 0 < size n := by unfold size; positivity
  have hl : (1/2:ℝ) ≤ ((Fin.last (n+2)).val:ℝ) / size n := by
    apply (le_div_iff₀ hN).mpr
    simp only [Fin.val_last,Nat.cast_add,Nat.cast_ofNat,size]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hd : initialProfileCell n (Fin.last (n+2)) ∩ Ico 0 (1/2) = ∅ := by
    ext x
    constructor
    · intro hx
      exact (not_lt_of_ge (hl.trans hx.1.1) hx.2.2).elim
    · simp
  rw [temperatureCell_energy,hd]; simp

end H2Path.Model.ResearchQuestion

