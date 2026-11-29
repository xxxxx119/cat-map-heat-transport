import H2Analysis.ClockDerivative
import H2Analysis.Glued
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
namespace H2Path.Model

/-- Rotation removing the original clockwise quarter-turn term from momentum. -/
def undoClockRotation (θ : ℝ) (p : Plane) : Plane := fun d =>
  if d = 0 then Real.cos θ * p 0 - Real.sin θ * p 1
  else Real.sin θ * p 0 + Real.cos θ * p 1

def elasticForce {n : ℕ} (ω : ℝ) (q : Field n) (i : Site n) : Plane := fun d =>
  q (next i) d + q (prev i) d - (2+ω^2) * q i d

/-- For the actual glued path, differentiating the inverse rotation in a cell
cancels the fast force exactly and leaves the rotated elastic force. -/
theorem catState_undoClockRotation_hasDerivAt {n : ℕ} (ω : ℝ) {ε : ℝ} (hε : 0 < ε)
    (w : Sample n) (hσ : w.2.2 ∈ unitInterval) (i : Site n) (s : ℝ) (hs : 0 < s)
    (hsw : ∀ j : ℕ, w.2.2+s/ε ≠ (j:ℝ)) :
    HasDerivAt (fun t => undoClockRotation (clockAngle (w.2.1 i) ε w.2.2 t)
        ((catState ω ε w t).2 i))
      (undoClockRotation (clockAngle (w.2.1 i) ε w.2.2 s)
        (elasticForce ω (catState ω ε w s).1 i)) s := by
  let θ := clockAngle (w.2.1 i) ε w.2.2
  let z := catState ω ε w
  let k := ⌊w.2.2+s/ε⌋₊
  let v := cellGenerator ω ε w.2.1 k (z s)
  have hθ := clockAngle_hasDerivAt (w.2.1 i) hε hσ hs hsw
  have hz : HasDerivAt z v s := catState_hasDerivAt ω hε w hσ s hs hsw
  have hp : HasDerivAt (fun t => (z t).2) v.2 s :=
    (ContinuousLinearMap.snd ℝ (Field n) (Field n)).hasFDerivAt.comp_hasDerivAt s hz
  have hp' := hasDerivAt_pi.mp (hasDerivAt_pi.mp hp i)
  apply hasDerivAt_pi.mpr
  intro d
  fin_cases d
  · change HasDerivAt (fun t => Real.cos (θ t) * (z t).2 i 0 - Real.sin (θ t) * (z t).2 i 1)
      (Real.cos (θ s) * elasticForce ω (z s).1 i 0 - Real.sin (θ s) * elasticForce ω (z s).1 i 1) s
    convert (hθ.cos.mul (hp' 0)).sub (hθ.sin.mul (hp' 1)) using 1
    dsimp only [v, cellGenerator, elasticForce, quarterTurn, θ, k]
    simp
    ring
  · change HasDerivAt (fun t => Real.sin (θ t) * (z t).2 i 0 + Real.cos (θ t) * (z t).2 i 1)
      (Real.sin (θ s) * elasticForce ω (z s).1 i 0 + Real.cos (θ s) * elasticForce ω (z s).1 i 1) s
    convert (hθ.sin.mul (hp' 0)).add (hθ.cos.mul (hp' 1)) using 1
    dsimp only [v, cellGenerator, elasticForce, quarterTurn, θ, k]
    simp
    ring

end H2Path.Model
