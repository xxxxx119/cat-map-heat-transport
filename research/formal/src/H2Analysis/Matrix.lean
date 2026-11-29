import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace H2Path
open Matrix

/-- The pinned Fourier multiplier has a positive bound independent of the two modes. -/
theorem pinned_denominator {a b c ω : ℝ} (ha : ω^2 ≤ a) (hb : ω^2 ≤ b)
    (hc : 0 < c) (hω : 0 < ω) :
    0 < 4*c^2*ω^2 ∧ 4*c^2*ω^2 ≤ (a-b)^2+2*c^2*(a+b) := by
  constructor
  · positivity
  · have := mul_nonneg (sq_nonneg c) (show 0 ≤ (a-ω^2)+(b-ω^2) by linarith)
    nlinarith [sq_nonneg (a-b)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev SqMat (ι : Type*) := Matrix ι ι ℝ

/-- Real Hilbert–Schmidt pairing, written as tr(CᵀB). -/
noncomputable def hs (C B : SqMat ι) : ℝ := Matrix.trace (C.transpose * B)

noncomputable def bracket (B L : SqMat ι) : SqMat ι := B*L - L*B

theorem bracket_symmetric (B L : SqMat ι) (hB : B.transpose = B)
    (hL : L.transpose = -L) : (bracket B L).transpose = bracket B L := by
  simp only [bracket, Matrix.transpose_sub, Matrix.transpose_mul, hL, hB, neg_mul, mul_neg]
  abel

theorem bracket_skew_adjoint (C B L : SqMat ι) (hL : L.transpose = -L) :
    hs C (bracket B L) = -hs (bracket C L) B := by
  have hcyc := Matrix.trace_mul_cycle C.transpose B L
  simp only [bracket, hs, Matrix.transpose_sub, Matrix.transpose_mul, hL, neg_mul, mul_neg,
    sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_neg, ← Matrix.mul_assoc]
  linarith

theorem bracket_dissipation (B L : SqMat ι) (hL : L.transpose = -L) :
    hs B (bracket (bracket B L) L) = -hs (bracket B L) (bracket B L) :=
  bracket_skew_adjoint B (bracket B L) L hL

theorem identity_dissipation (L : SqMat ι) : bracket 1 L = 0 := by
  simp [bracket]

end H2Path
