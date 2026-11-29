import BridgeQuestionB

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory

namespace H2Path.Model.ResearchQuestion

def angleAt (e s : ℝ≥0) (b : WienerPath) : ℝ :=
  Real.sqrt (e : ℝ) * b (s / e) / Real.sqrt 2

theorem wienerAngle_coe_time {n : ℕ} (e s : ℝ≥0) (b : WienerField n) (i : Site n) :
    wienerAngle (e : ℝ) b s i = angleAt e s (b i) := by
  simp [wienerAngle, angleAt, ← NNReal.coe_div]

theorem measurable_angleAt (e s : ℝ≥0) : Measurable (angleAt e s) := by
  exact (measurable_const.mul (continuous_eval_const (s/e)).measurable).div_const _

theorem angleAt_increments {e : ℝ≥0} (he : e ≠ 0) :
    HasIndepIncrements (angleAt e) (wienerLaw : Measure WienerPath) := by
  intro m t hmono
  have h := ((scaled_wiener_isBrownian he).hasIndepIncrements m t hmono).comp
    (fun _ (x : ℝ) => x / Real.sqrt 2) (fun _ => measurable_id.div_const _)
  simpa only [angleAt, Function.comp_def, sub_div] using h

theorem angleAt_increment_hasLaw {e : ℝ≥0} (he : e ≠ 0) (s h : ℝ≥0) :
    HasLaw (fun b => angleAt e (s+h) b - angleAt e s b)
      (gaussianReal 0 (h/2)) (wienerLaw : Measure WienerPath) := by
  have H := gaussianReal_div_const
    (((scaled_wiener_isBrownian he).shift s).hasLaw_eval h) (Real.sqrt 2)
  have hs : NNReal.mk (Real.sqrt 2 ^ 2) (sq_nonneg _) = 2 := by
    apply NNReal.eq
    change (Real.sqrt 2)^2 = (2 : ℝ)
    norm_num
  rw [hs] at H
  simpa only [zero_div, Pi.sub_apply, sub_div, angleAt] using H

set_option maxHeartbeats 800000 in
/-- Sitewise product of the angle-increment laws in a uniform time mesh. -/
theorem wienerAngle_mesh_hasLaw {e : ℝ≥0} (he : e ≠ 0) (h : ℝ≥0) (n m : ℕ) :
    HasLaw (fun (b : WienerField n) (i : Site n) (j : Fin m) =>
      wienerAngle (e : ℝ) b ((j.val : ℝ)*h+h) i -
      wienerAngle (e : ℝ) b ((j.val : ℝ)*h) i)
      (Measure.pi (fun _ : Site n =>
        Measure.pi (fun _ : Fin m => gaussianReal 0 (h/2)))) (siteWienerLaw n) := by
  let t := fun j : Fin (m+1) => (j.val : ℝ≥0)*h
  have ht : Monotone t := fun a b hab => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hab) (by positivity)
  let X := fun (j : Fin m) (b : WienerPath) =>
    angleAt e ((j.val : ℝ≥0)*h+h) b - angleAt e ((j.val : ℝ≥0)*h) b
  have hX : iIndepFun X (wienerLaw : Measure WienerPath) := by
    simpa only [X,t,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      using angleAt_increments he m t ht
  have hl : HasLaw (fun (b : WienerPath) (j : Fin m) => X j b)
      (Measure.pi (fun _ : Fin m => gaussianReal 0 (h/2))) (wienerLaw : Measure WienerPath) :=
    hX.hasLaw_pi (fun j => angleAt_increment_hasLaw he ((j.val : ℝ≥0)*h) h)
  have hm : Measurable (fun (b : WienerPath) j => X j b) :=
    Measurable.of_eval fun j => (measurable_angleAt _ _).sub (measurable_angleAt _ _)
  have hp := (measurePreserving_pi
    (fun _ : Site n => (wienerLaw : Measure WienerPath))
    (fun _ : Site n => Measure.pi (fun _ : Fin m => gaussianReal 0 (h/2)))
    (fun _ => hl.measurePreserving hm)).hasLaw
  apply hp.congr
  apply Filter.Eventually.of_forall
  intro b
  funext i j
  have ha (u : ℝ≥0) := wienerAngle_coe_time e u b i
  simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast] using
    congrArg₂ (fun x y : ℝ => x - y) (ha ((j.val : ℝ≥0)*h+h)) (ha ((j.val : ℝ≥0)*h))

end H2Path.Model.ResearchQuestion
