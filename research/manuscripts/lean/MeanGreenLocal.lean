import MeanGreen
import MeanCorrelations
import MeanShift

noncomputable section
open H2Path
namespace H2Path.Model.ResearchQuestion

def meanGreenDelta {n} (a : Site n → ℝ) (i : Site n) := a (next i)-a i

private def siteFunctional {n} (a : Site n → ℝ) : (Site n → ℝ) →ₗ[ℝ] ℝ where
  toFun := meanSiteSum a
  map_add' f g := by simp only [meanSiteSum,Pi.add_apply,mul_add,Finset.sum_add_distrib,add_div]
  map_smul' c f := by
    simp only [meanSiteSum,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm (a _) c,← Finset.mul_sum]
    ring

private def qqAt {n} (x : State n) (k : ℤ) (i : Site n) :=
  ∑ d : Fin 2, x.1 i d * x.1 (meanShift n k i) d

private def ppAt {n} (x : State n) (i : Site n) := ∑ d : Fin 2, x.2 i d*x.2 i d

private theorem shiftedQQ {n} (a : Site n → ℝ) (x : State n) (k : ℤ) :
    meanQQ (meanGreenDelta a) (meanShift n k) x =
      siteFunctional a (fun i => qqAt x k (prev i)) - siteFunctional a (qqAt x k) := by
  let f := qqAt x k
  have h := Equiv.sum_comp (meanNext (n:=n)) (fun i => a i*f (prev i))
  change (∑ i, a (next i)*f (prev (next i))) = ∑ i, a i*f (prev i) at h
  simp only [prev_next] at h
  change (∑ i, (a (next i)-a i)*f i)/size n = (∑ i, a i*f (prev i))/size n -
    (∑ i, a i*f i)/size n
  simp only [sub_mul,Finset.sum_sub_distrib,h,sub_div]

private theorem shift1 {n} (i : Site n) : meanShift n 1 i = next i := by
  simpa using meanShift_succ (n:=n) 0 i

private theorem shift2 {n} (i : Site n) : meanShift n 2 i = next (next i) := by
  simpa only [show (1:ℤ)+1=2 by norm_num,shift1] using meanShift_succ (n:=n) 1 i

/-- The weighted local energy decomposes into the diagonal momentum, QQ₀, QQ₁,
and a first difference of the test weight. -/
theorem meanGreen_energy_exact {n} (ω : ℝ) (a : Site n → ℝ) (x : State n) :
    2*meanSiteSum a (energyAt ω x) =
      meanPP a (meanShift n 0) x + (ω^2+2)*meanQQ a (meanShift n 0) x -
      2*meanQQ a (meanShift n 1) x + meanQQ (meanGreenDelta a) (meanShift n 0) x -
      2*meanQQ (meanGreenDelta a) (meanShift n 1) x := by
  let L := siteFunctional a
  let p := ppAt x
  let q := qqAt x
  have h : (2:ℝ) • energyAt ω x = p + (ω^2+2) • q 0 - (2:ℝ) • q 1 +
      ((fun i => q 0 (prev i))-q 0) - (2:ℝ) • ((fun i => q 1 (prev i))-q 1) := by
    funext i
    simp only [p,q,ppAt,qqAt,energyAt,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      meanShift_zero,Equiv.refl_apply,shift1,next_prev,Fin.sum_univ_two]
    ring
  have hp : meanPP a (meanShift n 0) x = L p := by rw [meanShift_zero]; rfl
  rw [hp,shiftedQQ,shiftedQQ]
  have hv := congrArg L h
  simp only [map_add,map_sub,map_smul,smul_eq_mul] at hv
  exact hv

/-- Weighted fluctuation-dissipation observable in terms of offsets 0, 1, 2,
with the two weight-difference terms retained exactly. -/
theorem meanGreen_u_exact {n} (ω : ℝ) (a : Site n → ℝ) (x : State n) :
    meanSiteSum a (oscLocalU ω x) =
      meanPP a (meanShift n 0) x - ω^2*meanQQ a (meanShift n 0) x +
      2*meanQQ a (meanShift n 1) x - meanQQ a (meanShift n 0) x -
      meanQQ a (meanShift n 2) x + meanQQ (meanGreenDelta a) (meanShift n 1) x -
      meanQQ (meanGreenDelta a) (meanShift n 2) x := by
  let L := siteFunctional a
  let p := ppAt x
  let q := qqAt x
  have h : oscLocalU ω x = p - (ω^2) • q 0 + (2:ℝ) • q 1 - q 0 - q 2 +
      ((fun i => q 1 (prev i))-q 1) - ((fun i => q 2 (prev i))-q 2) := by
    funext i
    simp only [p,q,ppAt,qqAt,oscLocalU,oscBond,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      meanShift_zero,Equiv.refl_apply,shift1,shift2,next_prev,Fin.sum_univ_two]
    ring
  have hp : meanPP a (meanShift n 0) x = L p := by rw [meanShift_zero]; rfl
  rw [hp,shiftedQQ,shiftedQQ]
  have hv := congrArg L h
  simp only [map_add,map_sub,map_smul,smul_eq_mul] at hv
  exact hv

end H2Path.Model.ResearchQuestion
