import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! A concrete target declaration. No theorem asserting the target is exported. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology BigOperators ENNReal

namespace H2Path.Model

abbrev Site (n : ℕ) := Fin (n + 3)
abbrev Plane := Fin 2 → ℝ
abbrev Field (n : ℕ) := Site n → Plane
abbrev State (n : ℕ) := Field n × Field n
/-- Slow state, fast site coordinates in Haar representatives, and a single clock. -/
abbrev Sample (n : ℕ) := State n × (Field n × ℝ)
abbrev Laws := (n : ℕ) → ProbabilityMeasure (Sample n)

def size (n : ℕ) : ℝ := (n : ℝ) + 3
def next {n} (i : Site n) : Site n :=
  ⟨(i.val + 1) % (n + 3), Nat.mod_lt _ (by omega)⟩
def prev {n} (i : Site n) : Site n :=
  ⟨(i.val + n + 2) % (n + 3), Nat.mod_lt _ (by omega)⟩

def energyAt {n} (ω : ℝ) (z : State n) (i : Site n) : ℝ :=
  (∑ d : Fin 2, ((z.2 i d)^2 + (z.1 i d - z.1 (prev i) d)^2 + ω^2 * (z.1 i d)^2)) / 2

def totalEnergy {n} (ω : ℝ) (z : State n) : ℝ := ∑ i, energyAt ω z i

def observe {n} (ω : ℝ) (z : State n) (φ : ℝ → ℝ) : ℝ :=
  (∑ i : Site n, energyAt ω z i * φ ((i.val : ℝ) / size n)) / size n

def catMap (y : Plane) : Plane := fun d =>
  if d = 0 then Int.fract (2 * y 0 + y 1) else Int.fract (y 0 + y 1)

def observable (y : Plane) : ℝ := Real.sin (2 * Real.pi * (y 0 + 2 * y 1))
def quarterTurn (v : Plane) : Plane := fun d => if d = 0 then v 1 else -v 0

/-- Linear right hand side on microcell k in the original slow-time equation. -/
def cellGenerator {n} (ω ε : ℝ) (y : Field n) (k : ℕ) (z : State n) : State n :=
  (z.2, fun i d =>
    z.1 (next i) d + z.1 (prev i) d - (2 + ω^2) * z.1 i d +
    (observable (catMap^[k] (y i)) / Real.sqrt ε) * quarterTurn (z.2 i) d)

/-- Exponential of a finite-dimensional constant generator applied to an initial vector. -/
def cellFlow {n} (g : State n → State n) (d : ℝ) (z : State n) : State n :=
  ∑' j : ℕ, (d^j / (j.factorial : ℝ)) • (g^[j] z)

def elapsed (σ ε s : ℝ) (k : ℕ) : ℝ :=
  max 0 (min s (ε * ((k : ℝ) + 1 - σ)) - max 0 (ε * ((k : ℝ) - σ)))

/-- Physical time s. Cells are composed in increasing order; the last can have length zero. -/
def catState {n} (ω ε : ℝ) (w : Sample n) (s : ℝ) : State n :=
  (List.range (⌊w.2.2 + s / ε⌋₊ + 1)).foldl
    (fun z k => cellFlow (cellGenerator ω ε w.2.1 k) (elapsed w.2.2 ε s k) z) w.1

/-- Ordinary derivative by its real punctured-neighborhood limit. -/
def derivativeAt (f : ℝ → ℝ) (v x : ℝ) : Prop :=
  Tendsto (fun h : ℝ => (f (x+h) - f x) / h) (𝓝[≠] (0 : ℝ)) (𝓝 v)

/-- Specification for comparison with the manuscript's original ODE. This is
an independent proof obligation for the concrete exponential representation. -/
def satisfiesCatIVP {n} (ω ε : ℝ) (w : Sample n) (z : ℝ → State n) : Prop :=
  z 0 = w.1 ∧ ContinuousOn z (Set.Ici 0) ∧
  ∀ s : ℝ, 0 < s → (∀ k : ℕ, w.2.2 + s / ε ≠ (k : ℝ)) →
    ∀ (i : Site n) (d : Fin 2),
      derivativeAt (fun t => (z t).1 i d) ((z s).2 i d) s ∧
      derivativeAt (fun t => (z t).2 i d)
        ((cellGenerator ω ε w.2.1 ⌊w.2.2 + s / ε⌋₊ (z s)).2 i d) s

def unitInterval : Set ℝ := Set.Ico 0 1

def fastInFundamentalDomain {n} (μ : Measure (Sample n)) : Prop :=
  ∀ᵐ w ∂μ, (∀ i d, w.2.1 i d ∈ unitInterval)

/-- All half-open coordinate rectangles and an arbitrary slow Borel set.
This specifies sitewise product Haar and independence from the full slow state. -/
def independentHaarRectangles {n} (μ : Measure (Sample n)) : Prop :=
  ∀ A : Set (State n), MeasurableSet A →
    ∀ a b : Field n, (∀ i d, 0 ≤ a i d ∧ a i d ≤ b i d ∧ b i d ≤ 1) →
      μ {w | w.1 ∈ A ∧ ∀ i d, w.2.1 i d ∈ Set.Ico (a i d) (b i d)} =
        μ {w | w.1 ∈ A} * ∏ i : Site n, ∏ d : Fin 2, ENNReal.ofReal (b i d - a i d)

def initialMean {n} (ω : ℝ) (μ : Measure (Sample n)) (φ : ℝ → ℝ) : ℝ :=
  ∫ w, observe ω w.1 φ ∂μ

def initialVar {n} (ω : ℝ) (μ : Measure (Sample n)) (φ : ℝ → ℝ) : ℝ :=
  ∫ w, (observe ω w.1 φ - initialMean ω μ φ)^2 ∂μ

def unitPeriodic (φ : ℝ → ℝ) : Prop := ∀ x : ℝ, φ (x+1) = φ x

/-- Periodic C^m unit ball using the maximum of the sup norms of all real derivatives. -/
def smoothUnitBall (m : ℕ) (φ : ℝ → ℝ) : Prop :=
  unitPeriodic φ ∧ ∃ jet : ℕ → ℝ → ℝ, jet 0 = φ ∧
    (∀ k ≤ m, Continuous (jet k) ∧ ∀ x : ℝ, |jet k x| ≤ 1) ∧
    (∀ k < m, ∀ x : ℝ, derivativeAt (jet k) (jet (k+1) x) x)

def linearEval {n} (a z : State n) : ℝ :=
  ∑ i : Site n, ∑ d : Fin 2, (a.1 i d * z.1 i d + a.2 i d * z.2 i d)

/-- All linear functionals in the energy-dual unit ball. -/
def fourthMoment (ω : ℝ) (laws : Laws) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (a : State n),
    (∀ z : State n, (linearEval a z)^2 ≤ 2 * totalEnergy ω z) →
      (∫ w : Sample n, |linearEval a w.1|^4 ∂(laws n : Measure (Sample n))) ≤ K

def legalInitial (ω : ℝ) (laws : Laws) (ρ : ProbabilityMeasure ℝ) : Prop :=
  (ρ : Measure ℝ) unitInterval = 1 ∧
  (∀ n, (∀ᵐ w ∂(laws n : Measure (Sample n)),
            totalEnergy ω w.1 = size n ∧ w.2.2 ∈ unitInterval) ∧
      fastInFundamentalDomain (laws n : Measure (Sample n)) ∧
      independentHaarRectangles (laws n : Measure (Sample n))) ∧
  (∀ φ : ℝ → ℝ, Continuous φ → unitPeriodic φ →
    Tendsto (fun n => initialMean ω (laws n : Measure (Sample n)) φ)
      atTop (𝓝 (∫ u, φ u ∂(ρ : Measure ℝ)))) ∧
  (∃ m : ℕ, ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ φ : ℝ → ℝ,
    smoothUnitBall m φ → initialVar ω (laws n : Measure (Sample n)) φ < δ) ∧
  fourthMoment ω laws

def diffusion (ω : ℝ) : ℝ := 2 / (2 + ω^2 + ω * Real.sqrt (ω^2 + 4))
def waveNumber (j : ℕ) : ℝ := 2 * Real.pi * ((j/2 : ℕ) : ℝ)
def trigTest (j : ℕ) (u : ℝ) : ℝ :=
  if j % 2 = 0 then Real.cos (waveNumber j * u) else Real.sin (waveNumber j * u)

def heatMode (ω : ℝ) (ρ : ProbabilityMeasure ℝ) (t : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-(2 * diffusion ω * (waveNumber j)^2 * t)) *
    ∫ u, trigTest j u ∂(ρ : Measure ℝ)

/-- Weak metric on positive unit-mass measures, evaluated via all real Fourier modes. -/
def heatDistance {n} (ω : ℝ) (ρ : ProbabilityMeasure ℝ) (t : ℝ) (z : State n) : ℝ :=
  ∑' j : ℕ, ((1 : ℝ) / 2)^(j+1) *
    min 1 |observe ω z (trigTest j) - heatMode ω ρ t j|

def badEvent {n} (ω ε T δ : ℝ) (ρ : ProbabilityMeasure ℝ) : Set (Sample n) :=
  {w | ∃ t ∈ Set.Icc (0 : ℝ) T,
    δ < heatDistance ω ρ t (catState ω ε w ((size n)^2 * t))}

/-- The original-law asymptotic statement as an explicit proposition. Typechecking
this definition does not produce an inhabitant or a proof of the hydrodynamic limit. -/
def catDynamicLLNTarget : Prop :=
  ∀ (ω : ℝ), 0 < ω → ∀ (laws : Laws) (ρ : ProbabilityMeasure ℝ),
    legalInitial ω laws ρ → ∀ α : ℝ, 4 < α → ∀ T : ℝ, 0 ≤ T → ∀ ε : ℕ → ℝ,
    (∀ n, 0 < ε n ∧ ε n ≤ (size n)^(-α)) → ∀ δ : ℝ, 0 < δ →
    Tendsto (fun n => (laws n : Measure (Sample n)) (badEvent ω (ε n) T δ ρ))
      atTop (𝓝 0)

end H2Path.Model
