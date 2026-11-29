import ConditionalCompensator
import ConditionalRestart
import ConditionalFiltration

noncomputable section
open MeasureTheory Set
open scoped NNReal

namespace H2Path.Model.ResearchQuestion

theorem drivenPath_restart_window {n} (ω : ℝ) (e s : ℝ≥0) (z : State n)
    {τ d : ℝ} (hτ : 0 ≤ τ) (hd : 0 ≤ d) (hend : (s:ℝ)+d ≤ τ)
    (b : WienerField n) {r : ℝ} (hr : r ∈ Icc 0 d) :
    drivenPath ω e z τ hτ (s+r) b = drivenPath ω e (drivenPath ω e z τ hτ s b) d hd r
        (futureWienerField (s/e) b) := by
  let θ := wienerAngle (e:ℝ) b
  let φ := wienerAngle (e:ℝ) (futureWienerField (s/e) b)
  have hθ := continuous_wienerAngle (e:ℝ) b
  have hφ := continuous_wienerAngle (e:ℝ) (futureWienerField (s/e) b)
  refine (referenceState_restart_on ω θ hθ z hτ s.2 hd hend hr).trans ?_
  apply referenceState_causal ω (restartAngle θ s) φ _ hφ _ hd hd hr.1 hr.2 hr.2
  intro v hv
  funext i
  exact wienerAngle_add_eq_future e s ⟨v,hv.1⟩ b i

private theorem closed_interval_primitive (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ r in Icc a b, f r) = ∫ r in a..b, f r := by
  rw [intervalIntegral.integral_of_le hab,setIntegral_congr_set Ioc_ae_eq_Icc]

def referenceDynkinIncrement {n} (ω ε : ℝ) (z : State n) (B : BilinearForm n)
    (τ : ℝ) (hτ : 0 ≤ τ) (s t : ℝ) (b : WienerField n) : ℝ :=
  quadraticValue B (drivenPath ω ε z τ hτ t b) -
  quadraticValue B (drivenPath ω ε z τ hτ s b) -
  ∫ r in Icc s t, quadraticGenerator ω B (drivenPath ω ε z τ hτ r b)

theorem referenceDynkinIncrement_eq_sub {n} (ω ε : ℝ) (z : State n) (B : BilinearForm n)
    {τ s t : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ τ) (b : WienerField n) :
    referenceDynkinIncrement ω ε z B τ hτ s t b =
      referenceMartingaleProcess ω ε z B τ hτ t b - referenceMartingaleProcess ω ε z B τ hτ s b :=
  (referenceMartingaleProcess_sub ω ε z B hτ hs hst ht b).symm

theorem referenceDynkinIncrement_restart {n} (ω : ℝ) (e s : ℝ≥0) (z : State n) (B : BilinearForm n)
    {τ t : ℝ} (hτ : 0 ≤ τ) (hst : (s:ℝ) ≤ t) (ht : t ≤ τ) (b : WienerField n) :
    referenceDynkinIncrement ω e z B τ hτ s t b =
      referenceMartingaleProcess ω e (drivenPath ω e z τ hτ s b) B (t-s) (sub_nonneg.mpr hst)
        (t-s) (futureWienerField (s/e) b) := by
  let d := t-(s:ℝ)
  have hd : 0 ≤ d := sub_nonneg.mpr hst
  have eqt : (s:ℝ)+d = t := by dsimp [d]; ring
  have hend : (s:ℝ)+d ≤ τ := eqt.trans_le ht
  have R := fun (r : ℝ) (hr : r ∈ Icc 0 d) =>
    drivenPath_restart_window ω e s z hτ hd hend b hr
  have endpt := R d ⟨hd,le_rfl⟩
  rw [eqt] at endpt
  have start := R 0 ⟨le_rfl,hd⟩
  rw [add_zero] at start
  let g (r : ℝ) := quadraticGenerator ω B (drivenPath ω e z τ hτ r b)
  have shift : (∫ r in Icc (s:ℝ) t, g r) = ∫ r in Icc 0 d, g (s+r) := by
    rw [closed_interval_primitive _ hst,closed_interval_primitive _ hd,
      intervalIntegral.integral_comp_add_left,add_zero,eqt]
  let X := drivenPath ω e z τ hτ s b
  let V (r : ℝ) := drivenPath ω e X d hd r (futureWienerField (s/e) b)
  have integralEq : (∫ r in Icc (s:ℝ) t, g r) =
      ∫ r in Icc 0 d, quadraticGenerator ω B (V r) := by
    refine shift.trans (setIntegral_congr_fun measurableSet_Icc ?_)
    exact fun r hr => congrArg (quadraticGenerator ω B) (R r hr)
  exact congrArg₂ (fun p q : ℝ => p-q)
    (congrArg₂ (fun u v : State n => quadraticValue B u - quadraticValue B v) endpt start) integralEq

end H2Path.Model.ResearchQuestion
