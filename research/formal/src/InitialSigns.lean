import H2Analysis.Model
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace H2Path.Model.ResearchQuestion

def initialBit (b : Bool) : ℝ := if b then 1 else -1

theorem initialBit_sq (b : Bool) : initialBit b ^ 2 = 1 := by cases b <;> norm_num [initialBit]

/-- The counting law on the sign cube, with each sign vector of mass 2⁻ᵐ. -/
def initialSignLaw (m : ℕ) : Measure (Fin m → Bool) := ((2:ℝ≥0∞)^m)⁻¹ • Measure.count

instance initialSignLaw_probability (m : ℕ) : IsProbabilityMeasure (initialSignLaw m) := by
  constructor
  change ((2:ℝ≥0∞)^m)⁻¹ * Measure.count (Set.univ : Set (Fin m → Bool)) = 1
  rw [← Finset.coe_univ,Measure.count_apply_finset]
  simp [ENNReal.inv_mul_cancel]

private def signAvg {m} (f : (Fin m → Bool) → ℝ) := (∑ s, f s)/(2:ℝ)^m

private theorem signAvg_add {m} (f g : (Fin m → Bool) → ℝ) :
    signAvg (fun s => f s + g s) = signAvg f + signAvg g := by
  simp [signAvg,Finset.sum_add_distrib,add_div]

private theorem signAvg_mul {m} (a : ℝ) (f : (Fin m → Bool) → ℝ) :
    signAvg (fun s => a*f s) = a*signAvg f := by
  simp [signAvg,← Finset.mul_sum,mul_div_assoc]

private theorem signAvg_const {m} (a : ℝ) : signAvg (fun _ : Fin m → Bool => a) = a := by
  simp [signAvg]

private theorem signAvg_succ {m} (f : (Fin (m+1) → Bool) → ℝ) :
    signAvg f = signAvg (fun s => (f (Fin.cons true s)+f (Fin.cons false s))/2) := by
  classical
  unfold signAvg
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Bool)).sum_comp f]
  simp only [Fintype.sum_prod_type,Fin.consEquiv_apply,Fintype.sum_bool]
  rw [← Finset.sum_div, Finset.sum_add_distrib,pow_succ]
  ring

private def signLinear {m} (c : Fin m → ℝ) (s : Fin m → Bool) := ∑ i, c i * initialBit (s i)

private theorem signLinear_cons {m} (c : Fin (m+1) → ℝ) (b : Bool) (s : Fin m → Bool) :
    signLinear c (Fin.cons b s) = c 0*initialBit b + signLinear (fun i => c i.succ) s := by
  simp [signLinear,Fin.sum_univ_succ]

private theorem signAvg_moments {m} (c : Fin m → ℝ) :
    signAvg (fun s => (signLinear c s)^2) = ∑ i, (c i)^2 ∧
    signAvg (fun s => (signLinear c s)^4) ≤ 3*(∑ i, (c i)^2)^2 := by
  induction m with
  | zero => simp [signLinear,signAvg]
  | succ m ih =>
    let d : Fin m → ℝ := fun i => c i.succ
    obtain ⟨h2,h4⟩ := ih d
    have E2 (s : Fin m → Bool) :
        ((signLinear c (Fin.cons true s))^2+(signLinear c (Fin.cons false s))^2)/2 =
          (c 0)^2 + (signLinear d s)^2 := by
      simp only [signLinear_cons,initialBit,d]; norm_num; ring
    have E4 (s : Fin m → Bool) :
        ((signLinear c (Fin.cons true s))^4+(signLinear c (Fin.cons false s))^4)/2 =
          (c 0)^4 + (6*(c 0)^2)*(signLinear d s)^2 + (signLinear d s)^4 := by
      simp only [signLinear_cons,initialBit,d]; norm_num; ring
    constructor
    · rw [signAvg_succ,show (∑ i, (c i)^2) = (c 0)^2+∑ i, (d i)^2 from Fin.sum_univ_succ _]
      simp only [E2]
      rw [signAvg_add (fun _ => (c 0)^2) (fun s => (signLinear d s)^2),signAvg_const,h2]
    · rw [signAvg_succ,show (∑ i, (c i)^2) = (c 0)^2+∑ i, (d i)^2 from Fin.sum_univ_succ _]
      simp only [E4]
      rw [signAvg_add (fun s => (c 0)^4 + (6*(c 0)^2)*(signLinear d s)^2)
        (fun s => (signLinear d s)^4),signAvg_add (fun _ => (c 0)^4)
        (fun s => (6*(c 0)^2)*(signLinear d s)^2),signAvg_const,signAvg_mul,h2]
      nlinarith [sq_nonneg ((c 0)^2)]

theorem initialSign_fourth {m : ℕ} (c : Fin m → ℝ) :
    (∫ s, |∑ i, c i * initialBit (s i)|^4 ∂initialSignLaw m) ≤ 3*(∑ i, (c i)^2)^2 := by
  simp only [initialSignLaw,integral_smul_measure,integral_count,smul_eq_mul,ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_ofNat,(by decide : Even 4).pow_abs]
  simpa only [signAvg,signLinear,div_eq_inv_mul] using (signAvg_moments c).2

end H2Path.Model.ResearchQuestion
