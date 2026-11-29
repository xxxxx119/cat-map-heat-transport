import H2Path.Local
import H2Analysis.Matrix
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp

namespace H2Path

/-- The frequency-domain identity specialized to complex covariances. The pinning
bound separately justifies division for real positive stiffnesses and noise. -/
theorem complex_covariance_resolvent
    (a b c q p u v f r₀ r₁ r₂ r₃ : ℂ)
    (h₀ : r₀ = -u-v) (h₁ : r₁ = b*q+c*u-p)
    (h₂ : r₂ = a*q+c*v-p) (h₃ : r₃ = a*u+b*v+2*c*p-2*c*f)
    (hd : (a-b)^2+2*c^2*(a+b) ≠ 0) :
    q = (4*c^2*f + c*(a+b+2*c^2)*r₀ + (2*c^2+b-a)*r₁ +
        (2*c^2+a-b)*r₂ + 2*c*r₃) / ((a-b)^2+2*c^2*(a+b)) := by
  apply (eq_div_iff hd).mpr
  rw [mul_comm]
  exact covariance_resolvent a b c q p u v f r₀ r₁ r₂ r₃ h₀ h₁ h₂ h₃

/-- One local momentum block of the gauge, with actual trigonometric entries. -/
theorem real_gauge_kinetic (θ x y : ℝ) :
    (Real.cos θ*x+Real.sin θ*y)^2 + (-Real.sin θ*x+Real.cos θ*y)^2 = x^2+y^2 :=
  rotation_isometry _ _ _ _ (Real.cos_sq_add_sin_sq θ)

end H2Path
