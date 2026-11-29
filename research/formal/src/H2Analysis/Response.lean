import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace H2Path

noncomputable def pinDisc (ω : ℝ) : ℝ := ω * Real.sqrt (ω^2+4)

noncomputable def greenRatio (ω : ℝ) : ℝ := (ω^2+2-pinDisc ω)/2

/-- The geometric kernel on the full integer lattice for pinning ω. -/
noncomputable def pinGreen (ω : ℝ) (j : ℤ) : ℝ := greenRatio ω ^ j.natAbs / pinDisc ω

private theorem pinDisc_pos {ω : ℝ} (h : 0 < ω) : 0 < pinDisc ω := by
  unfold pinDisc
  positivity

private theorem disc_square (ω : ℝ) : pinDisc ω ^ 2 = (ω^2+2)^2-4 := by
  unfold pinDisc
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ ω^2+4)]
  ring

theorem greenRatio_interval {ω : ℝ} (h : 0 < ω) : 0 < greenRatio ω ∧ greenRatio ω < 1 := by
  have hd := pinDisc_pos h
  have hp : greenRatio ω * (ω^2+2+pinDisc ω) = 2 := by
    unfold greenRatio
    nlinarith [disc_square ω]
  have hden : 2 < ω^2+2+pinDisc ω := by nlinarith [sq_nonneg ω]
  have hform : greenRatio ω = 2/(ω^2+2+pinDisc ω) :=
    (eq_div_iff (by linarith)).2 hp
  rw [hform]
  constructor
  · exact div_pos (by norm_num) (by linarith)
  · exact (div_lt_one (by linarith)).mpr hden

private theorem ratio_char (ω : ℝ) :
    (ω^2+2)*greenRatio ω - greenRatio ω^2 - 1 = 0 := by
  unfold greenRatio
  nlinarith [disc_square ω]

private theorem green_neighbour (ω : ℝ) (n : ℕ) :
    (ω^2+2) * (greenRatio ω^(n+1)/pinDisc ω) -
    greenRatio ω^(n+2)/pinDisc ω - greenRatio ω^n/pinDisc ω = 0 := by
  simp only [pow_succ, div_eq_mul_inv]
  linear_combination greenRatio ω ^ n * (pinDisc ω)⁻¹ * ratio_char ω

private theorem green_origin {ω : ℝ} (h : 0 < ω) :
    (ω^2+2) * (1/pinDisc ω) - greenRatio ω/pinDisc ω -
    greenRatio ω/pinDisc ω = 1 := by
  field_simp [(pinDisc_pos h).ne']
  unfold greenRatio
  ring

/-- The two-sided discrete Green equation, at every lattice site including the source. -/
theorem green_lattice_equation {ω : ℝ} (h : 0 < ω) (j : ℤ) :
    (ω^2+2) * pinGreen ω j - pinGreen ω (j+1) - pinGreen ω (j-1) =
      if j=0 then 1 else 0 := by
  cases j with
  | ofNat n =>
    cases n with
    | zero => simpa [pinGreen] using green_origin h
    | succ n =>
      rw [if_neg (by simp only [Int.ofNat_eq_natCast]; omega),
          show (Int.ofNat (n+1)+1) = Int.ofNat (n+2) by simp only [Int.ofNat_eq_natCast]; omega,
          show (Int.ofNat (n+1)-1) = Int.ofNat n by simp only [Int.ofNat_eq_natCast]; omega]
      exact green_neighbour ω n
  | negSucc n =>
    rw [if_neg (by omega),
        show Int.negSucc n + 1 = -(Int.ofNat n) by simp only [Int.ofNat_eq_natCast]; omega,
        show Int.negSucc n - 1 = Int.negSucc (n+1) by omega]
    simp only [pinGreen, Int.natAbs_neg]
    change (ω^2+2) * (greenRatio ω^(n+1)/pinDisc ω) -
      greenRatio ω^n/pinDisc ω - greenRatio ω^(n+2)/pinDisc ω = 0
    linarith [green_neighbour ω n]

/-- The heat coefficient obtained from the zero and first Green entries. -/
theorem green_transport_coefficient {ω : ℝ} (h : 0 < ω) :
    1-ω^2*(pinGreen ω 0 + pinGreen ω 1) = 2/(ω^2+2+ω*Real.sqrt (ω^2+4)) := by
  change 1-ω^2*(pinGreen ω 0 + pinGreen ω 1) = 2/(ω^2+2+pinDisc ω)
  have hd := pinDisc_pos h
  have hp : 0 < ω^2+2+pinDisc ω := by positivity
  simp only [pinGreen, Int.natAbs_zero, Int.natAbs_one, pow_zero, pow_one]
  field_simp [hd.ne',hp.ne']
  unfold greenRatio
  linear_combination (ω^2/2+1) * disc_square ω

end H2Path
