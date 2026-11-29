import BridgeQuestionB

noncomputable section
open Set Filter
open scoped Topology

namespace H2Path.Model.ResearchQuestion

def elasticOperator (n : ℕ) (ω : ℝ) : State n →L[ℝ] State n :=
  LinearMap.toContinuousLinearMap {
    toFun := elasticDrift ω
    map_add' := by intro x y; ext i d <;> simp [elasticDrift, elasticForce] <;> ring
    map_smul' := by intro c x; ext i d <;> simp [elasticDrift, elasticForce] <;> ring }

def gaugeOperator {n : ℕ} (ω : ℝ) (θ : Site n → ℝ) : State n →L[ℝ] State n :=
  LinearMap.toContinuousLinearMap {
    toFun := referenceVelocity ω θ
    map_add' := by
      intro x y; ext i d <;> by_cases hd : d = 0 <;>
        simp [referenceVelocity,elasticForce,undoClockRotation,hd] <;> ring
    map_smul' := by
      intro c x; ext i d <;> by_cases hd : d = 0 <;>
        simp [referenceVelocity,elasticForce,undoClockRotation,hd] <;> ring }

def rotationOperator {n : ℕ} (θ : Site n → ℝ) : State n →L[ℝ] State n :=
  LinearMap.toContinuousLinearMap {
    toFun := rotateState θ
    map_add' := by
      intro x y; ext i d <;> by_cases hd : d = 0 <;>
        simp [rotateState,undoClockRotation,hd] <;> ring
    map_smul' := by
      intro c x; ext i d <;> by_cases hd : d = 0 <;>
        simp [rotateState,undoClockRotation,hd] <;> ring }

theorem rotateState_compose {n : ℕ} (a b : Site n → ℝ) (x : State n) :
    rotateState a (rotateState b x) = rotateState (a+b) x := by
  refine Prod.ext rfl ?_
  funext i d
  fin_cases d <;> simp [rotateState,undoClockRotation,Real.cos_add,Real.sin_add] <;> ring

theorem gauge_intertwines_elastic {n : ℕ} (ω : ℝ) (θ : Site n → ℝ) (z : State n) :
    rotateState θ (elasticDrift ω z) = referenceVelocity ω θ (rotateState θ z) := by
  apply Prod.ext
  · exact (congrArg Prod.snd (rotateState_inverse θ z)).symm
  · rfl

def elasticStep {n : ℕ} (ω h : ℝ) (z : State n) : State n :=
  NormedSpace.exp (h • elasticOperator n ω) z

def gaugeStep {n : ℕ} (ω : ℝ) (θ : Site n → ℝ) (h : ℝ) (z : State n) : State n :=
  NormedSpace.exp (h • gaugeOperator ω θ) z

theorem gaugeStep_hasDerivAt {n : ℕ} (ω : ℝ) (a : Site n → ℝ) (z : State n) (h : ℝ) :
    HasDerivAt (fun s => gaugeStep ω a s z) (referenceVelocity ω a (gaugeStep ω a h z)) h :=
  (ContinuousLinearMap.apply ℝ (State n) z).hasFDerivAt.comp_hasDerivAt h
    (hasDerivAt_exp_smul_const' (gaugeOperator ω a) h)

theorem elasticStep_hasDerivAt {n : ℕ} (ω : ℝ) (z : State n) (h : ℝ) :
    HasDerivAt (fun s => elasticStep ω s z) (elasticDrift ω (elasticStep ω h z)) h :=
  (ContinuousLinearMap.apply ℝ (State n) z).hasFDerivAt.comp_hasDerivAt h
    (hasDerivAt_exp_smul_const' (elasticOperator n ω) h)

theorem rotate_elasticStep {n : ℕ} (ω : ℝ) (a : Site n → ℝ) (h : ℝ) (z : State n) :
    rotateState a (elasticStep ω h z) = gaugeStep ω a h (rotateState a z) := by
  let +nondep : NormedAlgebra ℚ (State n →L[ℝ] State n) := .restrictScalars ℚ ℝ _
  have hi : SemiconjBy (rotationOperator a) (h • elasticOperator n ω) (h • gaugeOperator ω a) := by
    change _ * _ = _ * _
    apply ContinuousLinearMap.ext
    intro x
    change rotationOperator a (h • (elasticOperator n ω x)) = h • gaugeOperator ω a (rotateState a x)
    rw [map_smul]
    exact congrArg (fun z : State n => h • z) (gauge_intertwines_elastic ω a x)
  exact congrArg (fun A : State n →L[ℝ] State n => A z) hi.exp_right.eq

def referenceSplit {n : ℕ} (ω : ℝ) (θ : ℝ → Site n → ℝ) (h : ℝ) (z : State n) :
    ℕ → State n
  | 0 => z
  | k+1 => rotateState (fun i => -(θ ((k+1 : ℕ)*h) i - θ (k*h) i))
      (elasticStep ω h (referenceSplit ω θ h z k))

def gaugeSplit {n : ℕ} (ω : ℝ) (θ : ℝ → Site n → ℝ) (h : ℝ) (z : State n) :
    ℕ → State n
  | 0 => rotateState (θ 0) z
  | k+1 => gaugeStep ω (θ (k*h)) h (gaugeSplit ω θ h z k)

theorem reference_split_gauge_identity {n : ℕ} (ω : ℝ) (θ : ℝ → Site n → ℝ) (h : ℝ)
    (z : State n) (k : ℕ) :
    rotateState (θ (k*h)) (referenceSplit ω θ h z k) = gaugeSplit ω θ h z k := by
  induction k with
  | zero => simp [referenceSplit,gaugeSplit]
  | succ k ih =>
    simp only [referenceSplit,gaugeSplit,rotateState_compose]
    have eqθ : θ ((k+1 : ℕ)*h) + (fun i => -(θ ((k+1 : ℕ)*h) i - θ (k*h) i)) = θ (k*h) := by
      ext i; simp
    rw [eqθ,rotate_elasticStep,ih]

theorem elasticStep_totalEnergy {n : ℕ} (ω : ℝ) (z : State n) (h : ℝ) :
    totalEnergy ω (elasticStep ω h z) = totalEnergy ω z := by
  have vel (x : State n) : elasticDrift ω x = referenceVelocity ω 0 x := by
    ext i d <;> fin_cases d <;> simp [elasticDrift,referenceVelocity,undoClockRotation]
  have hd (s : ℝ) : HasDerivAt (fun u => totalEnergy ω (elasticStep ω u z)) 0 s := by
    have hh := totalEnergy_curve_derivative ω (elasticStep_hasDerivAt ω z s)
    simpa only [vel, referenceVelocity_energy_rate] using hh
  have H := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) h 0
  simpa [elasticStep] using H

theorem referenceSplit_totalEnergy {n : ℕ} (ω : ℝ) (θ : ℝ → Site n → ℝ) (h : ℝ)
    (z : State n) (k : ℕ) : totalEnergy ω (referenceSplit ω θ h z k) = totalEnergy ω z := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [referenceSplit,totalEnergy_rotateState,elasticStep_totalEnergy] using ih

end H2Path.Model.ResearchQuestion
