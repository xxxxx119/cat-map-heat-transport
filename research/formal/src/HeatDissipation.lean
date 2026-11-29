import DynkinSplit
import H2Analysis.Matrix
import Mathlib.Analysis.Matrix.Normed

noncomputable section
open Matrix Set MeasureTheory
open scoped Matrix.Norms.Elementwise
namespace H2Path.Model.ResearchQuestion

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

local instance : IsNormableSpace ℝ (SqMat ι) := inferInstanceAs (IsNormableSpace ℝ (ι → ι → ℝ))
local instance : NormedRing (SqMat ι →L[ℝ] SqMat ι) :=
  inferInstanceAs (NormedRing ((ι → ι → ℝ) →L[ℝ] (ι → ι → ℝ)))
local instance : NormedAlgebra ℝ (SqMat ι →L[ℝ] SqMat ι) :=
  inferInstanceAs (NormedAlgebra ℝ ((ι → ι → ℝ) →L[ℝ] (ι → ι → ℝ)))

def heatMatrixGenerator (A : SqMat ι) (J : κ → SqMat ι) (B : SqMat ι) : SqMat ι :=
  bracket B A + (1/4 : ℝ) • ∑ i, bracket (bracket B (J i)) (J i)

private def bracketLinear (L : SqMat ι) : SqMat ι →ₗ[ℝ] SqMat ι :=
  LinearMap.mulRight ℝ L - LinearMap.mulLeft ℝ L

def heatGeneratorOperator (A : SqMat ι) (J : κ → SqMat ι) : SqMat ι →L[ℝ] SqMat ι :=
  ((bracketLinear A) + (1/4 : ℝ) • ∑ i, (bracketLinear (J i)).comp (bracketLinear (J i))).toContinuousLinearMap

theorem heatGeneratorOperator_apply (A : SqMat ι) (J : κ → SqMat ι) (B : SqMat ι) :
    heatGeneratorOperator A J B = heatMatrixGenerator A J B := by
  simp [heatGeneratorOperator,heatMatrixGenerator,bracketLinear,bracket]

def heatBackward (A : SqMat ι) (J : κ → SqMat ι) (B : SqMat ι) (t : ℝ) : SqMat ι :=
  NormedSpace.exp (t • heatGeneratorOperator A J) B

theorem heatBackward_zero (A : SqMat ι) (J : κ → SqMat ι) (B : SqMat ι) : heatBackward A J B 0 = B := by
  simp [heatBackward]

theorem heatBackward_hasDerivAt (A : SqMat ι) (J : κ → SqMat ι) (B : SqMat ι) (t : ℝ) :
    HasDerivAt (heatBackward A J B) (heatMatrixGenerator A J (heatBackward A J B t)) t := by
  rw [← heatGeneratorOperator_apply]
  exact (ContinuousLinearMap.apply ℝ (SqMat ι) B).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' (heatGeneratorOperator A J) t)

private theorem bracket_transpose (M L : SqMat ι) (hL : L.transpose = -L) :
    (bracket M L).transpose = bracket M.transpose L := by
  simp only [bracket,transpose_sub,transpose_mul,hL,neg_mul,mul_neg]
  abel

theorem heatBackward_symmetric (A : SqMat ι) (J : κ → SqMat ι)
    (hA : A.transpose = -A) (hJ : ∀ i, (J i).transpose = -J i)
    (B : SqMat ι) (hB : B.transpose = B) (t : ℝ) :
    (heatBackward A J B t).transpose = heatBackward A J B t := by
  let T := (Matrix.transposeLinearEquiv ι ι ℝ ℝ).toLinearMap.toContinuousLinearMap
  have tr (M : SqMat ι) : T (heatGeneratorOperator A J M) = heatGeneratorOperator A J (T M) := by
    change (heatGeneratorOperator A J M).transpose = heatGeneratorOperator A J M.transpose
    simp_rw [heatGeneratorOperator_apply,heatMatrixGenerator,transpose_add,transpose_smul,transpose_sum,
      bracket_transpose _ _ hA,bracket_transpose _ _ (hJ _)]
  let +nondep : NormedAlgebra ℚ (SqMat ι →L[ℝ] SqMat ι) := .restrictScalars ℚ ℝ _
  have commute : SemiconjBy T (t • heatGeneratorOperator A J) (t • heatGeneratorOperator A J) := by
    apply ContinuousLinearMap.ext
    intro M
    change T (t • heatGeneratorOperator A J M) = t • heatGeneratorOperator A J (T M)
    rw [map_smul,tr]
  have eq := congrArg (fun P : SqMat ι →L[ℝ] SqMat ι => P B) commute.exp_right.eq
  change (heatBackward A J B t).transpose = heatBackward A J B.transpose t at eq
  simpa only [hB] using eq

theorem heat_hs_entries (C B : SqMat ι) :
    hs C B = ∑ j, ∑ i, C i j * B i j := rfl

theorem heat_hs_nonneg (B : SqMat ι) : 0 ≤ hs B B := by
  rw [heat_hs_entries]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem hs_comm_heat (C B : SqMat ι) : hs C B = hs B C := by
  simp_rw [heat_hs_entries,mul_comm]

private def heatPairing : SqMat ι →L[ℝ] SqMat ι →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun C := LinearMap.toContinuousLinearMap {
      toFun := hs C
      map_add' := by intro B D; simp [hs,Matrix.mul_add]
      map_smul' := by intro c B; simp [hs] }
    map_add' := by intro B D; ext C; change hs (B+D) C = hs B C + hs D C; simp [hs,Matrix.add_mul]
    map_smul' := by intro c B; ext C; change hs (c • B) C = c * hs B C; simp [hs] }

private theorem heatGenerator_pairing (A : SqMat ι) (J : κ → SqMat ι)
    (hA : A.transpose = -A) (hJ : ∀ i, (J i).transpose = -J i) (B : SqMat ι) :
    hs B (heatMatrixGenerator A J B) = -(1/4 : ℝ)*∑ i, hs (bracket B (J i)) (bracket B (J i)) := by
  have h := bracket_skew_adjoint B B A hA
  rw [hs_comm_heat (bracket B A) B] at h
  have hh : hs B (bracket B A) = 0 := by linarith
  change heatPairing B (bracket B A + (1/4 : ℝ) • _) = _
  rw [map_add,map_smul,map_sum]
  change hs B (bracket B A) + (1/4 : ℝ)*∑ i, hs B (bracket (bracket B (J i)) (J i)) = _
  simp_rw [hh,zero_add,bracket_dissipation B _ (hJ _),Finset.sum_neg_distrib]
  ring

private theorem heat_hs_derivAt {X : ℝ → SqMat ι} {V : SqMat ι} {t : ℝ} (hd : HasDerivAt X V t) :
    HasDerivAt (fun s => hs (X s) (X s)) (hs V (X t)+hs (X t) V) t := by
  have hd' : HasDerivAt (fun s (i j : ι) => X s i j) (fun i j => V i j) t := hd
  have h (i j : ι) : HasDerivAt (fun s => X s i j) (V i j) t :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hd' i) j
  simp only [heat_hs_entries,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun j _ => HasDerivAt.fun_sum (fun i _ => (h i j).mul (h i j)))

/-- Exact finite-dimensional energy dissipation in microscopic time with c=1/4. -/
theorem heatBackward_dissipation (A : SqMat ι) (J : κ → SqMat ι)
    (hA : A.transpose = -A) (hJ : ∀ i, (J i).transpose = -J i) (B : SqMat ι) {τ : ℝ} (hτ : 0 ≤ τ) :
    hs (heatBackward A J B τ) (heatBackward A J B τ) +
      (1/2 : ℝ) * ∫ t in Icc 0 τ, ∑ i, hs (bracket (heatBackward A J B t) (J i))
        (bracket (heatBackward A J B t) (J i)) = hs B B := by
  let X := heatBackward A J B
  let D := fun t => ∑ i, hs (bracket (X t) (J i)) (bracket (X t) (J i))
  have hX (t : ℝ) := heatBackward_hasDerivAt A J B t
  have h (t : ℝ) : HasDerivAt (fun u => hs (X u) (X u)) (-(1/2 : ℝ) * D t) t := by
    have d : HasDerivAt (fun u => hs (X u) (X u))
        (hs (heatMatrixGenerator A J (X t)) (X t) + hs (X t) (heatMatrixGenerator A J (X t))) t :=
      heat_hs_derivAt (X:=X) (hX t)
    rw [hs_comm_heat (heatMatrixGenerator A J (X t)) (X t),heatGenerator_pairing A J hA hJ] at d
    convert d using 1
    dsimp [D]
    ring
  have cx : Continuous X := continuous_iff_continuousAt.mpr (fun t => (hX t).continuousAt)
  have cd : Continuous D := by
    apply continuous_finsetSum
    intro i _
    let L := (bracketLinear (J i)).toContinuousLinearMap
    change Continuous (fun t => heatPairing (L (X t)) (L (X t)))
    exact (heatPairing.continuous.comp (L.continuous.comp cx)).clm_apply (L.continuous.comp cx)
  have I := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=τ) (fun t _ => h t)
    ((continuous_const.mul cd).intervalIntegrable ..)
  rw [intervalIntegral.integral_of_le hτ,← integral_Icc_eq_integral_Ioc,integral_const_mul] at I
  change -(1/2 : ℝ)*(∫ t in Icc 0 τ, D t) = hs (X τ) (X τ) - hs (heatBackward A J B 0) (heatBackward A J B 0) at I
  rw [heatBackward_zero] at I
  change hs (X τ) (X τ) + (1/2 : ℝ)*(∫ t in Icc 0 τ, D t) = _
  linarith

end H2Path.Model.ResearchQuestion
