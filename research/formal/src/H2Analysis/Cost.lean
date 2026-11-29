import H2Analysis.Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Filter Real
open scoped Topology

namespace H2Path

/-- With x = n²/ε, admissibility gives n^(2+α) ≤ x and n⁶ ≤ x^s. -/
private theorem power_budget {n ε α : ℝ} (hn : 1 ≤ n) (hε : 0 < ε)
    (hα : 4 < α) (hcap : ε ≤ n ^ (-α)) :
    n^6 ≤ (n^2/ε) ^ (6/(2+α)) := by
  have hn' : 0 < n := by linarith
  have hd : 0 < 2+α := by linarith
  have he : ε*n^α ≤ 1 := by
    rw [rpow_neg hn'.le, ← one_div] at hcap
    exact (le_div_iff₀ (rpow_pos_of_pos hn' α)).mp hcap
  have h : n ^ (2+α) ≤ n^2/ε := by
    apply (le_div_iff₀ hε).mpr
    rw [rpow_add hn', rpow_ofNat]
    calc
      n^2 * n^α * ε = n^2 * (ε*n^α) := by ring
      _ ≤ n^2 * 1 := mul_le_mul_of_nonneg_left he (sq_nonneg n)
      _ = n^2 := mul_one _
  have hh := rpow_le_rpow (rpow_nonneg hn'.le _) h (show 0 ≤ 6/(2+α) by positivity)
  rw [← rpow_mul hn'.le, show (2+α)*(6/(2+α))=6 by field_simp, rpow_ofNat] at hh
  exact hh

theorem pc_cost_uniform : PcCostUniform := by
  intro α hα T hT η hη
  let s : ℝ := 6/(2+α)
  have hs : s < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hlim : Tendsto (fun x : ℝ => (log x)^4 / x^(1-s)) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (sub_pos.mpr hs)).tendsto_div_nhds_zero
  have hη' : (0 : ℝ) < η/81 := by positivity
  obtain ⟨X,hX⟩ := eventually_atTop.1 (hlim.eventually_lt_const hη')
  obtain ⟨n₀,hn₀⟩ := exists_nat_ge (max (max X (2+T)) (max 1 (exp 1)))
  refine ⟨n₀, ?_⟩
  intro n hn ε hε hcap
  have hnR : max (max X (2+T)) (max 1 (exp 1)) ≤ (n:ℝ) :=
    hn₀.trans (by exact_mod_cast hn)
  have hN : (1:ℝ) ≤ n := (le_max_left 1 (exp 1)).trans ((le_max_right _ _).trans hnR)
  have hN' : (0:ℝ) < n := by linarith
  have he₁ : ε ≤ 1 := hcap.trans (rpow_le_one_of_one_le_of_nonpos hN (by linarith))
  let x : ℝ := (n:ℝ)^2/ε
  have hxN : (n:ℝ) ≤ x := by
    apply (le_div_iff₀ hε).mpr
    calc
      (n:ℝ) * ε ≤ n * (1:ℝ) := mul_le_mul_of_nonneg_left he₁ hN'.le
      _ ≤ (n:ℝ)^2 := by nlinarith
  have hx₁ := hN.trans hxN
  have hx : 0 < x := by linarith
  have hxAll := hnR.trans hxN
  have hxX : X ≤ x := (le_max_left X (2+T)).trans ((le_max_left _ _).trans hxAll)
  have hxT : 2+T ≤ x := (le_max_right X (2+T)).trans ((le_max_left _ _).trans hxAll)
  have hxE : exp 1 ≤ x := (le_max_right 1 (exp 1)).trans ((le_max_right _ _).trans hxAll)
  have hlog : 1 ≤ log x := by simpa using log_le_log (exp_pos 1) hxE
  have harg : 2 + T*x ≤ x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hxT) hx.le]
  have harg₁ : 1 ≤ 2 + T*x := by nlinarith [mul_nonneg hT hx.le]
  have hlog' : 1 + log (2 + T*x) ≤ 3 * log x := by
    have := log_le_log (by linarith) harg
    rw [log_pow] at this
    norm_num at this
    linarith
  have hlog₀ : 0 ≤ 1 + log (2 + T*x) := by linarith [log_nonneg harg₁]
  have hb : (n:ℝ)^6 ≤ x^s := power_budget hN hε hα hcap
  have hsmall : (log x)^4 / x^(1-s) < η/81 := hX x hxX
  have hpos := rpow_pos_of_pos hx (1-s)
  calc
    (n:ℝ)^4 * ε * (1 + log (2 + (n:ℝ)^2*T/ε))^4 =
        ((n:ℝ)^6 / x) * (1 + log (2 + T*x))^4 := by
      dsimp [x]
      rw [show (n:ℝ)^2*T/ε = T*((n:ℝ)^2/ε) by ring]
      congr 1
      field_simp
    _ ≤ (x^s/x) * (3*log x)^4 := mul_le_mul (div_le_div_of_nonneg_right hb hx.le)
        (pow_le_pow_left₀ hlog₀ hlog' _) (by positivity) (by positivity)
    _ = 81*((log x)^4/x^(1-s)) := by
      rw [← rpow_sub_one hx.ne', show s-1 = -(1-s) by ring, rpow_neg hx.le]
      ring
    _ < η := by linarith

end H2Path
