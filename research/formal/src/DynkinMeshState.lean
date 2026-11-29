import DynkinSplit
import DynkinIncrementHistory

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory

namespace H2Path.Model.ResearchQuestion

open private continuous_rotateState_apply from H2Analysis.ReferenceMeasurable

def physicalMeshStep {n} (ω h : ℝ) (x : State n) (u : Site n → ℝ) : State n :=
  rotateState (-u) (elasticStep ω h x)

theorem continuous_physicalMeshStep {n} (ω h : ℝ) :
    Continuous (fun p : State n × (Site n → ℝ) => physicalMeshStep ω h p.1 p.2) := by
  apply continuous_rotateState_apply (fun i => ((continuous_apply i).comp continuous_snd).neg)
  exact (NormedSpace.exp (h • elasticOperator n ω)).continuous.comp continuous_fst

theorem physicalMeshStep_energy {n} (ω h : ℝ) (x : State n) (u : Site n → ℝ) :
    totalEnergy ω (physicalMeshStep ω h x u) = totalEnergy ω x := by
  rw [physicalMeshStep,totalEnergy_rotateState,elasticStep_totalEnergy]

/-- Split state as a function of the old mesh angles alone. -/
def sampledSplit {n} (ω h : ℝ) (z : State n) :
    (k : ℕ) → (Site n → Fin (k+1) → ℝ) → State n
  | 0, _ => z
  | k+1, a =>
    physicalMeshStep ω h (sampledSplit ω h z k (fun i j => a i j.castSucc))
      (fun i => a i (Fin.last (k+1)) - a i (Fin.last k).castSucc)

theorem continuous_sampledSplit {n} (ω h : ℝ) (z : State n) (k : ℕ) :
    Continuous (sampledSplit ω h z k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    let restrict := fun (a : Site n → Fin (k+1+1) → ℝ) (i : Site n) (j : Fin (k+1)) =>
      a i j.castSucc
    let delta := fun (a : Site n → Fin (k+1+1) → ℝ) (i : Site n) =>
      a i (Fin.last (k+1)) - a i (Fin.last k).castSucc
    have hr : Continuous restrict := continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply j.castSucc).comp (continuous_apply i)
    have hd : Continuous delta := by unfold delta; fun_prop
    exact (continuous_physicalMeshStep ω h).comp ((ih.comp hr).prodMk hd)

theorem sampledSplit_energy {n} (ω h : ℝ) (z : State n) (k : ℕ) (a : Site n → Fin (k+1) → ℝ) :
    totalEnergy ω (sampledSplit ω h z k a) = totalEnergy ω z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sampledSplit,physicalMeshStep_energy,ih]

theorem sampledSplit_eq_referenceSplit {n} (ω h : ℝ) (z : State n) (k : ℕ)
    (θ : ℝ → Site n → ℝ) :
    sampledSplit ω h z k (fun i j => θ (j.val*h) i) = referenceSplit ω θ h z k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sampledSplit,Fin.val_castSucc,Fin.val_last,ih,referenceSplit]; rfl

def randomSplit {n} (ω : ℝ) (e h : ℝ≥0) (z : State n) (k : ℕ) (b : WienerField n) :=
  referenceSplit ω (wienerAngle (e : ℝ) b) h z k

theorem history_to_randomSplit {n} (ω : ℝ) (e h : ℝ≥0) (z : State n) (k : ℕ) (b : WienerField n) :
    sampledSplit ω h z k (angleHistory e (fun j : Fin (k+1) => (j.val : ℝ≥0)*h) b) =
      randomSplit ω e h z k b := by
  unfold randomSplit
  rw [← sampledSplit_eq_referenceSplit]
  congr 1

theorem measurable_randomSplit {n} (ω : ℝ) (e h : ℝ≥0) (z : State n) (k : ℕ) :
    Measurable (randomSplit ω e h z k) := by
  have H : randomSplit ω e h z k = (sampledSplit ω h z k) ∘
      (@angleHistory n (k+1) e (fun j => (j.val : ℝ≥0)*h)) :=
    funext fun b => (history_to_randomSplit ω e h z k b).symm
  rw [H]
  exact (continuous_sampledSplit ω h z k).measurable.comp (measurable_angleHistory _ _)

theorem randomSplit_succ {n} (ω : ℝ) (e h : ℝ≥0) (z : State n) (k : ℕ) (b : WienerField n) :
    randomSplit ω e h z (k+1) b =
    physicalMeshStep ω h (randomSplit ω e h z k b) (newAngleField e ((k : ℝ≥0)*h) h b) := by
  simp only [randomSplit, referenceSplit, physicalMeshStep, newAngleField, NNReal.coe_add,
    NNReal.coe_mul,NNReal.coe_natCast, Nat.cast_add, Nat.cast_one, add_mul, one_mul,Pi.neg_def]

end H2Path.Model.ResearchQuestion
