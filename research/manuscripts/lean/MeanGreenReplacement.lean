import MeanGreenOccupation
import MeanRecurrence

noncomputable section
open Set Filter
open scoped Topology
namespace H2Path.Model.ResearchQuestion

/-- The integrated replacement for the actual Wiener-driven chain on the original
energy shell, uniformly over every positive scale and every macro time in [0,T]. -/
theorem meanReplacement_uniform {ω T : ℝ} (hω : 0 < ω) (hT : 0 ≤ T) (j : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ (ε : ℝ) (_he : 0 < ε) (z : State n) (_hz : totalEnergy ω z = size n)
      (t : ℝ) (_ht : t ∈ Icc 0 T),
      |meanOcc ω ε z T hT t (meanReplacementObservable ω j)| ≤ δ := by
  apply meanWindows_uniform (f:=fun w : MeanWindow ω T => meanWinOcc w (meanReplacementObservable ω j)) _ hδ
  exact mean_green_observable_tendsto hω (meanWQ j) (meanWP j 0) _
    (meanWQ_green hω hT j) (meanGreen_occupation_tendsto hω j)

end H2Path.Model.ResearchQuestion
