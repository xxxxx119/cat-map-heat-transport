import H2Analysis.WienerDriver
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators

namespace H2Path.Model

set_option maxHeartbeats 1200000

/-- Supremum of the powered absolute increment over a closed unit cell. -/
def wienerCellPower (p : ℕ) (a : ℝ≥0) (w : WienerPath) : ℝ≥0∞ :=
  ⨆ t : Icc (0:ℝ≥0) 1, edist (w (a+t)) (w a) ^ p

theorem measurable_wienerCellPower (p : ℕ) (a : ℝ≥0) : Measurable (wienerCellPower p a) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iSup
  intro t
  exact ((ENNReal.continuous_pow p).comp
    ((continuous_eval_const (a+t.val)).edist (continuous_eval_const a))).lowerSemicontinuous

/-- The Kolmogorov--Chentsov constant for even Brownian moments on a closed unit interval. -/
def wienerCellConstant (m : ℕ) : ℝ≥0∞ :=
  (Nat.doubleFactorial (2*m-1) : ℝ≥0∞) * constL 6 1 (2*m : ℕ) m (↑(1/8:ℝ≥0))

theorem wienerCellConstant_lt_top (m : ℕ) (hm : 2 ≤ m) : wienerCellConstant m < ∞ := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  unfold wienerCellConstant
  have hp : 0 < ((2*m : ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (by decide : 0 < 2) (by omega : 0 < m)
  have hb : (1/8:ℝ) < (m-1) / ((2*m : ℕ):ℝ) := by
    rw [lt_div_iff₀ hp]
    push_cast
    linarith
  have hc := constL_lt_top (c := 6) (d := 1) (p := ((2*m:ℕ):ℝ)) (q := (m:ℝ))
    (β := (1/8:ℝ≥0)) (by norm_num) (by norm_num) hp (by linarith : (1:ℝ) < m)
    (by simpa using hb)
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hc

/-- A uniform moment bound over translated unit intervals of the concrete Wiener law.
The Kolmogorov--Chentsov estimate is applied on a countable dense set and continuity
of every canonical path extends its bound to both endpoints and all interior times. -/
theorem wienerCellPower_lintegral (m : ℕ) (hm : 2 ≤ m) (a : ℝ≥0) :
    ∫⁻ w, wienerCellPower (2*m) a w ∂(wienerLaw : Measure WienerPath) ≤ wienerCellConstant m := by
  classical
  let I := Icc (0:ℝ≥0) 1
  obtain ⟨D,hDcount,hDI,hclosure⟩ := TopologicalSpace.exists_countable_dense_subset I
  let S := insert (0:ℝ≥0) D
  have hSI : S ⊆ I := insert_subset (by simp [I]) hDI
  have hSU : S ⊆ Ico (0:ℝ≥0) 2 := fun t ht => ⟨zero_le, (hSI ht).2.trans_lt (by norm_num)⟩
  let _ : Countable S := hDcount.insert 0
  let z : S := ⟨0, mem_insert _ _⟩
  let X (t : ℝ≥0) (w : WienerPath) := w (a+t)-w a
  have hX := (wienerLaw_isBrownian.toIsPreBrownianReal.shift a).isAEKolmogorovProcess (n := m) (by omega)
  have hC : Metric.HasCoveringExponent (Ico (0:ℝ≥0) 2) 6 1 := by
    have H := isCoverWithBoundedCoveringNumber_Ico_nnreal.hasBoundedCoveringNumber 1
    norm_num at H
    exact H
  let p := 2*m
  let major (w : WienerPath) :=
    ⨆ (s : S) (t : S), edist (X s w) (X t w) ^ (p:ℝ) / edist s t ^ ((1/8:ℝ)*p)
  have hmaj : ∫⁻ w, major w ∂(wienerLaw : Measure WienerPath) ≤ wienerCellConstant m := by
    have h := countable_kolmogorov_chentsov hC hX (by norm_num) (by exact_mod_cast Nat.lt_of_succ_le hm)
      (β := (1/8:ℝ≥0)) (by norm_num) S hSU
    simpa only [major, wienerCellConstant, X, p, Nat.cast_mul, Nat.cast_ofNat, ENNReal.coe_natCast,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using h
  apply le_trans (lintegral_mono (g := major) ?_) hmaj
  intro w
  let F (t : ℝ≥0) := edist (w (a+t)) (w a)^p
  have hF : Continuous F := (ENNReal.continuous_pow p).comp
    ((w.continuous.comp (continuous_const.add continuous_id)).edist continuous_const)
  have hDS : D ⊆ S := subset_insert _ _
  have hbd (t : S) : F t ≤ major w := by
    have hd : edist (t:ℝ≥0) (0:ℝ≥0) ≤ 1 := by
      rw [edist_dist, NNReal.dist_eq]
      rw [NNReal.coe_zero, sub_zero, ENNReal.ofReal_le_one]
      apply abs_le.mpr
      constructor
      · exact (by norm_num : (-1:ℝ) ≤ 0).trans (NNReal.coe_nonneg (t:ℝ≥0))
      · exact_mod_cast (hSI t.property).2
    have hp : edist (t:ℝ≥0) 0 ^ ((1/8:ℝ)*p) ≤ 1 := ENNReal.rpow_le_one hd (by positivity)
    have hbase : F t = edist (X t w) (X z w) ^ (p:ℝ) := by
      simp [F,X,z,ENNReal.rpow_natCast,edist_dist,Real.dist_eq]
    rw [hbase]
    calc
      _ = edist (X t w) (X z w) ^ (p:ℝ) / 1 := by simp
      _ ≤ edist (X t w) (X z w) ^ (p:ℝ) / edist t z ^ ((1/8:ℝ)*p) := by
        gcongr
        exact hp
      _ ≤ major w := (le_iSup (fun v : S => edist (X t w) (X v w) ^ (p:ℝ) /
        edist t v ^ ((1/8:ℝ)*p)) z).trans (le_iSup (fun b : S => ⨆ v : S,
          edist (X b w) (X v w) ^ (p:ℝ) / edist b v ^ ((1/8:ℝ)*p)) t)
  have h_closed : IsClosed {t | F t ≤ major w} := isClosed_le hF continuous_const
  have hsub : D ⊆ {t | F t ≤ major w} := fun t ht => hbd ⟨t,hDS ht⟩
  exact iSup_le fun t => (closure_minimal hsub h_closed) (hclosure t.property)

/-- The chance of a large within-cell fluctuation anywhere among the first L cells.
The exponent can be any even integer from four onward. -/
theorem wiener_max_cell_tail (m : ℕ) (hm : 2 ≤ m) (L : ℕ) (r : ℝ≥0) (hr : 0 < r) :
    (wienerLaw : Measure WienerPath) {w | ∃ j : ℕ, j < L ∧
      ∃ t ∈ Icc (0:ℝ≥0) 1, (r:ℝ≥0∞) < edist (w ((j:ℝ≥0)+t)) (w j)} ≤
      L * wienerCellConstant m / (r:ℝ≥0∞)^(2*m) := by
  let p := 2*m
  let Z (w : WienerPath) := ∑ j ∈ Finset.range L, wienerCellPower p j w
  have hZ : Measurable Z :=
    Finset.measurable_sum _ (fun j _ => measurable_wienerCellPower p j)
  have hmass : (∫⁻ w, Z w ∂(wienerLaw : Measure WienerPath)) ≤ L*wienerCellConstant m := by
    dsimp only [Z]
    rw [lintegral_finsetSum' (Finset.range L) (f := fun j : ℕ => wienerCellPower p j)
      (fun j _ => (measurable_wienerCellPower p j).aemeasurable)]
    calc
      _ ≤ ∑ _ ∈ Finset.range L, wienerCellConstant m :=
        Finset.sum_le_sum (fun j _ => wienerCellPower_lintegral m hm j)
      _ = _ := by simp [nsmul_eq_mul]
  apply le_trans (measure_mono (t := {w | (r:ℝ≥0∞)^p ≤ Z w}) ?_)
  · exact (meas_ge_le_lintegral_div hZ.aemeasurable (pow_ne_zero _ (by exact_mod_cast hr.ne'))
      (by finiteness)).trans (ENNReal.div_le_div_right hmass _)
  · rintro w ⟨j,hj,t,ht,hbig⟩
    exact (pow_le_pow_left' hbig.le p).trans ((le_iSup (fun v : Icc (0:ℝ≥0) 1 =>
      edist (w ((j:ℝ≥0)+v)) (w j)^p) ⟨t,ht⟩).trans (Finset.single_le_sum
        (f := fun k : ℕ => wienerCellPower p k w) (fun _ _ => zero_le) (Finset.mem_range.mpr hj)))

/-- Expected squared maximum of the interpolation oscillations on L cells.
For each fixed m ≥ 2 the bound grows only as L to the power 1/m. -/
theorem wiener_max_cell_second_moment (m : ℕ) (hm : 2 ≤ m) (L : ℕ) :
    (∫⁻ w, ⨆ j : Fin L, wienerCellPower 2 j.val w ∂(wienerLaw : Measure WienerPath)) ≤
      (L * wienerCellConstant m)^(1/(m:ℝ)) := by
  let Z (w : WienerPath) := ∑ j ∈ Finset.range L, wienerCellPower (2*m) j w
  have hZ : Measurable Z := Finset.measurable_sum _ (fun k _ => measurable_wienerCellPower (2*m) k)
  have hm' : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hpos : 0 < (m:ℝ) := lt_trans zero_lt_one hm'
  have hinv : 0 ≤ 1/(m:ℝ) := by positivity
  have hpow (x : ℝ≥0∞) : x^2 = (x^(2*m))^(1/(m:ℝ)) := by
    rw [← ENNReal.rpow_natCast x (2*m), ← ENNReal.rpow_mul, Nat.cast_mul]
    have hh : ((2:ℕ):ℝ)*(m:ℝ)*(1/m) = 2 := by
      field_simp
      norm_num
    rw [hh]
    norm_num
  have hp (w : WienerPath) : (⨆ j : Fin L, wienerCellPower 2 j.val w) ≤ (Z w)^(1/(m:ℝ)) := by
    apply iSup_le
    intro j
    apply iSup_le
    intro t
    rw [hpow]
    apply ENNReal.rpow_le_rpow _ hinv
    apply le_trans (le_iSup (fun u : Icc (0:ℝ≥0) 1 =>
      edist (w ((j.val:ℝ≥0)+u)) (w j.val)^(2*m)) t)
    exact Finset.single_le_sum (f := fun k : ℕ => wienerCellPower (2*m) k w)
      (fun _ _ => zero_le) (Finset.mem_range.mpr j.isLt)
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (wienerLaw : Measure WienerPath)
    (Real.HolderConjugate.conjExponent hm') (f := fun w => (Z w)^(1/(m:ℝ))) (g := fun _ => 1)
    (hZ.aemeasurable.pow_const _) aemeasurable_const
  have hi : ∀ x : ℝ≥0∞, (x^(1/(m:ℝ)))^(m:ℝ) = x := fun x => by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hpos.ne', ENNReal.rpow_one]
  have hl : (∫⁻ w, (Z w)^(1/(m:ℝ)) ∂(wienerLaw : Measure WienerPath)) ≤
      (∫⁻ w, Z w ∂(wienerLaw : Measure WienerPath))^(1/(m:ℝ)) := by
    simpa only [Pi.mul_apply, mul_one, hi, ENNReal.one_rpow, lintegral_one, measure_univ] using hholder
  refine (lintegral_mono hp).trans (hl.trans (ENNReal.rpow_le_rpow ?_ hinv))
  dsimp only [Z]
  rw [lintegral_finsetSum' (Finset.range L) (f := fun j : ℕ => wienerCellPower (2*m) j)
    (fun j _ => (measurable_wienerCellPower _ _).aemeasurable)]
  calc
    _ ≤ ∑ _ ∈ Finset.range L, wienerCellConstant m :=
      Finset.sum_le_sum fun j _ => wienerCellPower_lintegral m hm j
    _ = _ := by simp [nsmul_eq_mul]

end H2Path.Model
