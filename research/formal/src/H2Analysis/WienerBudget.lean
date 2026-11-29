import H2Analysis.CoupledAngleCost
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open Filter Real MeasureTheory
open scoped Topology ENNReal NNReal BigOperators

namespace H2Path.Model

set_option maxHeartbeats 1000000

private theorem mesh_power_bound (n : ℕ) {ε T α q : ℝ} (hα : 4 < α) (hT : 0 ≤ T)
    (he : 0 < ε) (hcap : ε ≤ (size n)^(-α)) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    (size n)^4 * ε * (meshHorizon n ε T : ℝ)^q ≤
      (T+3)^q * (size n)^(4-α+(α+2)*q) := by
  let N := size n
  have hn : 1 ≤ N := by dsimp [N,size]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hn0 : 0 < N := by linarith
  have he1 := hcap.trans (Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith))
  have hx : 1 ≤ N^2/ε := (le_div_iff₀ he).mpr (by nlinarith [sq_nonneg (N-1)])
  have hl : (meshHorizon n ε T : ℝ) ≤ (T+3)*(N^2/ε) := by
    have hceil := (Nat.ceil_lt_add_one (show 0 ≤ N^2*T/ε by positivity)).le
    dsimp [meshHorizon]
    push_cast
    change (⌈N^2*T/ε⌉₊:ℝ) + 2 ≤ _
    calc
      _ ≤ (N^2*T/ε + 1) + 2 := by linarith
      _ ≤ (T+3)*(N^2/ε) := by rw [show N^2*T/ε = T*(N^2/ε) by ring]; nlinarith
  have hfac := Real.rpow_le_rpow (Nat.cast_nonneg (meshHorizon n ε T)) hl hq
  have hpow := Real.rpow_le_rpow he.le hcap (sub_nonneg.mpr hq1)
  have hepow : ε / ε^q = ε^(1-q) := by rw [Real.rpow_sub he, Real.rpow_one]
  have hn2 : (N^2)^q = N^(2*q) := by rw [Real.rpow_mul hn0.le, Real.rpow_ofNat]
  change N^4 * ε * _ ≤ _
  calc
    _ ≤ N^4 * ε * ((T+3)*(N^2/ε))^q := mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = (T+3)^q * (N^(4+2*q) * ε^(1-q)) := by
      rw [Real.mul_rpow (by linarith) (by positivity), Real.div_rpow (sq_nonneg N) he.le,
        hn2, Real.rpow_add hn0, Real.rpow_ofNat, ← hepow]
      ring
    _ ≤ (T+3)^q * (N^(4+2*q) * (N^(-α))^(1-q)) := by gcongr
    _ = _ := by
      rw [← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
      congr 2
      ring

/-- The finite-moment Wiener oscillation bound suffices all the way down to
the strict threshold. The integer moment order is fixed before the sequence ε. -/
theorem exists_wiener_budget_order (α : ℝ) (hα : 4 < α) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ T : ℝ, 0 ≤ T → ∀ ε : ℕ → ℝ,
      (∀ n, 0 < ε n ∧ ε n ≤ (size n)^(-α)) →
      Tendsto (fun n => (size n)^4 * ε n * (meshHorizon n (ε n) T : ℝ)^(1/(m:ℝ)))
        atTop (𝓝 0) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 2 ((α+2)/(α-4)))
  have hm2 : 2 < (m:ℝ) := (le_max_left _ _).trans_lt hm
  have hm0 : (0:ℝ) < m := by linarith
  have hm' := (div_lt_iff₀ (show 0 < α-4 by linarith)).mp ((le_max_right _ _).trans_lt hm)
  have hneg : 4-α+(α+2)*(1/(m:ℝ)) < 0 := by
    rw [mul_one_div]
    have hh := (div_lt_iff₀ hm0).mpr (show α+2 < (α-4)*m by nlinarith only [hm'])
    linarith
  refine ⟨m, by exact_mod_cast hm2.le, fun T hT ε he => ?_⟩
  have hs : Tendsto size atTop atTop := by
    change Tendsto (fun n : ℕ => (n:ℝ)+3) atTop atTop
    exact Filter.tendsto_atTop_add_const_right atTop (3:ℝ) tendsto_natCast_atTop_atTop
  let e := 4-α+(α+2)*(1/(m:ℝ))
  have hr : Tendsto (fun n => (size n)^e) atTop (𝓝 0) := by
    have he0 : 0 < -e := neg_pos.mpr hneg
    simpa only [Function.comp_def, neg_neg] using ((tendsto_rpow_neg_atTop he0).comp hs)
  have hub : Tendsto (fun n : ℕ => (T+3)^(1/(m:ℝ))*(size n)^e) atTop (𝓝 0) := by
    simpa only [mul_zero] using hr.const_mul ((T+3)^(1/(m:ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ : ℕ => (0:ℝ))
    tendsto_const_nhds hub (fun n => ?_) (fun n => ?_)
  · exact mul_nonneg (mul_nonneg (by positivity) (he n).1.le)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · exact mesh_power_bound n hα hT (he n).1 (he n).2 (by positivity) ((div_le_one hm0).mpr (by linarith))

private theorem mesh_log_le (n : ℕ) {ε T α : ℝ} (hα : 4 < α) (hT : 0 ≤ T)
    (he : 0 < ε) (hcap : ε ≤ (size n)^(-α)) :
    (1+Real.log (2+(meshHorizon n ε T:ℝ)))^4 ≤
      (1+Real.log (2+(size n)^2*(T+1)/ε))^4 := by
  have hN : 3 ≤ size n := by unfold size; linarith [Nat.cast_nonneg (α := ℝ) n]
  have he1 := hcap.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
  have hx : 3 ≤ (size n)^2/ε := (le_div_iff₀ he).mpr (by nlinarith [sq_nonneg (size n-3)])
  have hL : (meshHorizon n ε T:ℝ) ≤ (size n)^2*T/ε + 3 := by
    have hceil := (Nat.ceil_lt_add_one (show 0 ≤ (size n)^2*T/ε from div_nonneg (mul_nonneg (sq_nonneg _) hT) he.le)).le
    unfold meshHorizon
    push_cast
    linarith
  have hsum : (size n)^2*(T+1)/ε = (size n)^2*T/ε + (size n)^2/ε := by ring
  have hlog := Real.log_le_log (by positivity : 0 < 2+(meshHorizon n ε T:ℝ))
    (show 2+(meshHorizon n ε T:ℝ) ≤ 2+(size n)^2*(T+1)/ε by rw [hsum]; linarith)
  have hnon := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (meshHorizon n ε T)] :
    1 ≤ 2+(meshHorizon n ε T:ℝ))
  exact pow_le_pow_left₀ (by linarith) (by linarith) 4

/-- Mean of the time-uniform site-averaged angular majorant under the actual joint law. -/
def physicalAngleMean (hA : oneSiteStrongApprox) (laws : Laws) (ε : ℕ → ℝ)
    (T : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ x, (∑ i : Site n, coupledAngleEnvelope (ε n) (meshHorizon n (ε n) T)
    (x.1.2.1 i,x.2 i)) / (n+3:ℕ) ∂(physicalJoint hA laws ε T n : Measure (DrivenSample n))

/-- The full angular cost is little-o of the inverse fourth power of the chain size.
The single-site mesh coupling is the only stochastic approximation hypothesis here. -/
theorem physicalJoint_weighted_angle_mean_tendsto (hA : oneSiteStrongApprox)
    {ω α T : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ)
    (hα : 4 < α) (hT : 0 ≤ T) (ε : ℕ → ℝ)
    (he : ∀ n, 0 < ε n ∧ ε n ≤ (size n)^(-α)) :
    Tendsto (fun n => ENNReal.ofReal ((size n)^4) * physicalAngleMean hA laws ε T n)
      atTop (𝓝 0) := by
  obtain ⟨m, hm, hmLimit⟩ := exists_wiener_budget_order α hα
  let q := 1 / (m:ℝ)
  let L (n : ℕ) := meshHorizon n (ε n) T
  let C := strongConstant hA
  let K := wienerCellConstant m
  let D := K.toReal^q
  let W (n : ℕ) := (size n)^4*ε n*(L n:ℝ)^q
  let Q (n : ℕ) := H2Path.comparisonBudget (size n) (ε n) (T+1)
  let B (n : ℕ) := (3*(9+C))*Q n + (3*D)*W n
  have hC : 0 ≤ C := (Classical.choose_spec hA).1
  have hK : K ≠ ⊤ := (wienerCellConstant_lt_top m hm).ne
  have hD : 0 ≤ D := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hW : Tendsto W atTop (𝓝 0) := hmLimit T hT ε he
  have he' (n : ℕ) : 0 < ε n ∧ ε n ≤ ((n+3:ℕ):ℝ)^(-α) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat, size] using he n
  have hQ : Tendsto Q atTop (𝓝 0) := by
    simpa only [Q,size,Nat.cast_add,Nat.cast_ofNat] using H2Path.admissible_budget_tendsto α (T+1)
      hα (by linarith) ε he'
  have hB : Tendsto B atTop (𝓝 0) := by
    simpa only [B,mul_zero,add_zero] using (hQ.const_mul (3*(9+C))).add (hW.const_mul (3*D))
  have hUpper : Tendsto (fun n => ENNReal.ofReal (B n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hB
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ : ℕ => (0:ℝ≥0∞))
    tendsto_const_nhds hUpper (fun _ => zero_le) (fun n => ?_)
  let P := (1+Real.log (2+(L n:ℝ)))^4
  let R := (1+Real.log (2+(size n)^2*(T+1)/ε n))^4
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hPR : P ≤ R := mesh_log_le n hα hT (he n).1 (he n).2
  have htime : 0 ≤ (size n)^2*(T+1)/ε n := div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (he n).1.le
  have hge : 1 ≤ R := one_le_pow₀ (by linarith [Real.log_nonneg (show 1 ≤ 2+(size n)^2*(T+1)/ε n by linarith)]) 
  have hweight : 9+C*P ≤ (9+C)*R := by nlinarith [mul_le_mul_of_nonneg_left hPR hC]
  have hrpow : ((L n : ℝ≥0∞)*K)^q = ENNReal.ofReal ((L n:ℝ)^q * D) := by
    calc
      _ = (ENNReal.ofReal (L n:ℝ) * ENNReal.ofReal K.toReal)^q := by
        rw [ENNReal.ofReal_toReal hK]; simp
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_rpow_of_nonneg
          (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg) hq,
          Real.mul_rpow (Nat.cast_nonneg _) ENNReal.toReal_nonneg]
  have hOne : physicalAngleMean hA laws ε T n ≤ ENNReal.ofReal (3*ε n) *
      (9+ENNReal.ofReal (C*P)+((L n:ℝ≥0∞)*K)^q) :=
    physicalJoint_lintegral_angle_cost hA hl ε T n m hm
  calc
    _ ≤ ENNReal.ofReal ((size n)^4) * (ENNReal.ofReal (3*ε n) *
        (9+ENNReal.ofReal (C*P)+((L n:ℝ≥0∞)*K)^q)) :=
      mul_le_mul_of_nonneg_left hOne zero_le
    _ = ENNReal.ofReal ((size n)^4*(3*ε n*(9+C*P+(L n:ℝ)^q*D))) := by
      rw [hrpow, ENNReal.ofReal_mul (by positivity : 0 ≤ (size n)^4),
        ENNReal.ofReal_mul (mul_nonneg (by norm_num) (he n).1.le),
        ENNReal.ofReal_add (by positivity) (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hD),
        ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 9) (mul_nonneg hC hP)]
      norm_num
    _ ≤ ENNReal.ofReal (B n) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = (3*((size n)^4*ε n))*(9+C*P) + (3*D)*W n := by dsimp only [W]; ring
        _ ≤ (3*((size n)^4*ε n))*((9+C)*R) + (3*D)*W n :=
          add_le_add (mul_le_mul_of_nonneg_left hweight (mul_nonneg (by norm_num)
            (mul_nonneg (by positivity) (he n).1.le))) le_rfl
        _ = B n := by dsimp only [B, Q, R, H2Path.comparisonBudget]; ring

/-- Uniform-in-time probability estimate for the actual realized angular errors
after averaging their squares over sites at the fourth-power chain-size scale. -/
theorem physicalJoint_weighted_angle_probability (hA : oneSiteStrongApprox)
    {ω α T : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ)
    (hα : 4 < α) (hT : 0 ≤ T) (ε : ℕ → ℝ)
    (he : ∀ n, 0 < ε n ∧ ε n ≤ (size n)^(-α)) (r : ℝ≥0) (hr : 0 < r) :
    Tendsto (fun n => (physicalJoint hA laws ε T n : Measure (DrivenSample n))
      {x | ∃ s ∈ Set.Icc 0 ((size n)^2*T), (r:ℝ≥0∞) < ENNReal.ofReal ((size n)^4) *
        ((∑ i : Site n, ENNReal.ofReal ((clockAngle (x.1.2.1 i) (ε n) x.1.2.2 s -
          wienerAngle (ε n) x.2 s i)^2)) / (n+3:ℕ))}) atTop (𝓝 0) := by
  let U (n : ℕ) := ENNReal.ofReal ((size n)^4) * physicalAngleMean hA laws ε T n
  have hU : Tendsto U atTop (𝓝 0) := physicalJoint_weighted_angle_mean_tendsto hA hl hα hT ε he
  have hr' : (r:ℝ≥0∞) ≠ 0 := by exact_mod_cast hr.ne'
  have hb : Tendsto (fun n => U n / (r:ℝ≥0∞)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, zero_mul] using ENNReal.Tendsto.mul_const hU
      (Or.inr (ENNReal.inv_ne_top.mpr hr') : (0:ℝ≥0∞) ≠ 0 ∨ (r:ℝ≥0∞)⁻¹ ≠ ∞)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ : ℕ => (0:ℝ≥0∞))
    tendsto_const_nhds hb (fun _ => zero_le) (fun n => ?_)
  let L := meshHorizon n (ε n) T
  let F (i : Site n) (x : DrivenSample n) := coupledAngleEnvelope (ε n) L (x.1.2.1 i,x.2 i)
  let Z (x : DrivenSample n) := ENNReal.ofReal ((size n)^4) * ((∑ i, F i x)/(n+3:ℕ))
  have hF (i : Site n) : Measurable (F i) := (measurable_coupledAngleEnvelope _ _).comp
    (((measurable_pi_apply i).comp measurable_fst.snd.fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hZ : Measurable Z := measurable_const.mul ((Finset.measurable_sum _ (fun i _ => hF i)).div_const _)
  apply le_trans (measure_mono_ae (t := {x | (r:ℝ≥0∞) ≤ Z x}) ?_)
  · have hbnd := meas_ge_le_lintegral_div (μ := (physicalJoint hA laws ε T n : Measure (DrivenSample n)))
      hZ.aemeasurable hr' ENNReal.coe_ne_top
    dsimp only [Z] at hbnd
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hbnd
    exact hbnd
  · filter_upwards [physicalJoint_angle_majorant hA hl ε T n (he n).1] with x hx
    rintro ⟨s,hs,hrx⟩
    exact hrx.le.trans (mul_le_mul_of_nonneg_left
      (ENNReal.div_le_div_right (Finset.sum_le_sum (fun i _ => hx i s hs)) _) zero_le)

end H2Path.Model

