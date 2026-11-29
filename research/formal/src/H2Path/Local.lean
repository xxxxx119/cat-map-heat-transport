import Std

namespace H2Path
open Lean.Grind
variable {R : Type u} [CommRing R]

/-- The Fourier covariance system after multiplication by its determinant. -/
theorem covariance_resolvent
    (a b c q p u v f r₀ r₁ r₂ r₃ : R)
    (h₀ : r₀ = -u-v) (h₁ : r₁ = b*q+c*u-p)
    (h₂ : r₂ = a*q+c*v-p) (h₃ : r₃ = a*u+b*v+2*c*p-2*c*f) :
    ((a-b)^2+2*c^2*(a+b))*q =
      4*c^2*f + c*(a+b+2*c^2)*r₀ + (2*c^2+b-a)*r₁ +
      (2*c^2+a-b)*r₂ + 2*c*r₃ := by
  rw [h₀, h₁, h₂, h₃]
  grind

/-- Rotation preserves the two-component kinetic quadratic form. -/
theorem rotation_isometry (u v x y : R) (h : u^2 + v^2 = 1) :
    (u*x+v*y)^2 + (-v*x+u*y)^2 = x^2+y^2 := by
  calc
    _ = (u^2+v^2)*(x^2+y^2) := by grind
    _ = _ := by rw [h]; grind

/-- One component of the microscopic current identity, multiplied by 2c.
The first two terms are the two product-rule contributions to 2c A F.
The third is the damped-noise contribution to 2c G F. -/
theorem current_identity (qₘ q qₚ qₚₚ p pₚ pin c : R) :
    let r := qₚ-q
    let rₘ := q-qₘ
    let rₚ := qₚₚ-qₚ
    let force := r-rₘ-pin*q
    let forceₚ := rₚ-r-pin*qₚ
    let u := p^2-pin*q^2+r*rₘ
    let uₚ := pₚ^2-pin*qₚ^2+rₚ*r
    (pₚ-p)*(pₚ+p) + r*(forceₚ+force) + c*r*(pₚ-p) - c*r*(pₚ+p) -
      (uₚ-u) = 2*c*(-p*r) := by
  dsimp
  grind

/-- One component of EQI, expressed in neighboring positions and local momentum. -/
theorem equipartition_identity (qm q qp p pin : R) :
    let rm := q-qm
    let r := qp-q
    p^2 - rm^2 - pin*q^2 =
      -(q*r-qm*rm) + (p^2-pin*q^2+q*(r-rm)) := by
  dsimp
  grind

/-- Conditional variance expansion after disjoint left/right noises give zero covariance. -/
theorem block_variance (varL varC varRa varRb covLC covCRa covCRb : R) :
    let anchor := varL+varC+varRa+2*covLC+2*covCRa
    let leftBoundary := varC+varRa+2*covCRa
    let rightBoundary := varC+varRb+2*covCRb
    varL+varC+varRb+2*covLC+2*covCRb = anchor-leftBoundary+rightBoundary := by
  dsimp
  grind

/-- Sum at the integer times 0,...,n-1. -/
def timeSum (f : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => timeSum f n + f n

theorem variance_clock (base edge : Nat → R) (n : Nat) :
    edge 0 + timeSum (fun j => base j - edge j + edge (j+1)) n =
      timeSum base n + edge n := by
  induction n with
  | zero => simp [timeSum]; grind
  | succ n ih =>
    simp only [timeSum]
    grind

/-- Nonzero torus modes of the specified cat cannot return to the initial mode or
its negative. The coordinates here start at (1,2) and evolve by Mᵀ = M. -/
def frequency : Nat → Nat × Nat
  | 0 => (1,2)
  | n+1 => let (x,y) := frequency n; (2*x+y,x+y)

theorem frequency_growth (n : Nat) :
    n + 1 ≤ (frequency n).1 ∧ 1 ≤ (frequency n).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [frequency]
    omega

theorem no_frequency_return (n : Nat) (hn : 0 < n) :
    (frequency n).1 ≠ 1 := by
  have h := (frequency_growth n).1
  omega

end H2Path
