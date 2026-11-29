import MeanGreenLocal
import MeanWindow
import MeanPairBounds

noncomputable section
open H2Path Set Filter MeasureTheory
open scoped Topology
namespace H2Path.Model.ResearchQuestion

def meanGreenWeight (ω : ℝ) : ℝ := |1+diffusion ω|+1+|diffusion ω/2|

private theorem greenWeight_nonneg (ω : ℝ) : 0 ≤ meanGreenWeight ω := by
  unfold meanGreenWeight
  positivity

private theorem meanGreen_shell {n} {ω : ℝ} (hω : 0 < ω) (j : ℕ) (x : State n)
    (hx : totalEnergy ω x = size n) :
    let a := meanPhi n j
    |meanReplacementObservable ω j x - meanGreenExpression ω (meanPP a (meanShift n 0) x)
      (meanQQ a (meanShift n 0) x) (meanQQ a (meanShift n 1) x) (meanQQ a (meanShift n 2) x)| ≤
      meanGreenWeight ω*((2/ω^2)*(|waveNumber j|/size n)) := by
  let a := meanPhi n j
  let c := (2/ω^2)*(|waveNumber j|/size n)
  let err := fun (d : ℤ) => meanQQ (meanGreenDelta a) (meanShift n d) x
  have hp : 0 < size n := by unfold size; positivity
  have h : ∀ d, |err d| ≤ c := fun d =>
    meanQQ_bound hω _ _ x hx (div_nonneg (abs_nonneg _) hp.le) (meanPhi_step n j)
  have E := meanGreen_energy_exact ω a x
  have U := meanGreen_u_exact ω a x
  have hE : observe ω x (trigTest j) = meanSiteSum a (energyAt ω x) := by
    unfold observe meanSiteSum
    simp only [a,meanPhi,mul_comm (energyAt ω x _) _]
  have hh : meanReplacementObservable ω j x - meanGreenExpression ω (meanPP a (meanShift n 0) x)
      (meanQQ a (meanShift n 0) x) (meanQQ a (meanShift n 1) x) (meanQQ a (meanShift n 2) x) =
      (1+diffusion ω)*err 1-err 2-(diffusion ω/2)*err 0 := by
    rw [meanReplacementObservable_eq,hE]
    change meanSiteSum a (oscLocalU ω x) - _ - _ = _
    dsimp [meanGreenExpression,err]
    linear_combination U - (diffusion ω/2)*E
  change |meanReplacementObservable ω j x - meanGreenExpression ω (meanPP a (meanShift n 0) x) _ _ _|
    ≤ meanGreenWeight ω*c
  rw [hh]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul]
  calc
    _ ≤ |1+diffusion ω| * c+c+|diffusion ω/2| * c :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h 1) (abs_nonneg _)) (h 2))
        (mul_le_mul_of_nonneg_left (h 0) (abs_nonneg _))
    _ = _ := by unfold meanGreenWeight; ring

private def greenWeightP {n} (a : Site n → ℝ) (d : ℤ) : C(State n,ℝ) :=
  ⟨meanPP a (meanShift n d),by unfold meanPP meanPair meanSiteSum; fun_prop⟩

private def greenWeightQ {n} (a : Site n → ℝ) (d : ℤ) : C(State n,ℝ) :=
  ⟨meanQQ a (meanShift n d),by unfold meanQQ meanPair meanSiteSum; fun_prop⟩

/-- Uniform first-difference error after integration under the actual Wiener law,
with the original fixed horizon. -/
theorem meanGreen_occupation_bound {ω T : ℝ} (hω : 0 < ω) (j : ℕ) (w : MeanWindow ω T) :
    |meanWinOcc w (meanReplacementObservable ω j) -
      meanGreenExpression ω (meanWP j 0 w) (meanWQ j 0 w) (meanWQ j 1 w) (meanWQ j 2 w)| ≤
      (meanGreenWeight ω*(2/ω^2)*|waveNumber j| * T)/size w.n := by
  let a := meanPhi w.n j
  let L := meanOccLinear hω w.ε w.z T (w.ht.1.trans w.ht.2) w.ht
  let p := greenWeightP a 0
  let q := greenWeightQ a
  let R : C(State w.n,ℝ) := ⟨meanReplacementObservable ω j,by
    unfold meanReplacementObservable meanModeAverage oscLocalU oscBond energyAt; fun_prop⟩
  let f : C(State w.n,ℝ) := R - ((p-(ω^2) • q 0+(2:ℝ) • q 1-q 0-q 2) -
      (diffusion ω/2) • (p+(ω^2+2) • q 0-(2:ℝ) • q 1))
  have hh : meanWinOcc w (meanReplacementObservable ω j) -
      meanGreenExpression ω (meanWP j 0 w) (meanWQ j 0 w) (meanWQ j 1 w) (meanWQ j 2 w) = L f := by
    change L R - meanGreenExpression ω (L p) (L (q 0)) (L (q 1)) (L (q 2)) = L f
    simp only [f,map_add,map_sub,map_smul,smul_eq_mul,meanGreenExpression]
    ring
  rw [hh]
  have c := greenWeight_nonneg ω
  have hp : 0 < size w.n := by unfold size; positivity
  have B := meanOcc_bound (ω:=ω) (ε:=w.ε) (w.ht.1.trans w.ht.2) w.ht w.hz
    (f:=fun x => f x) (C:=meanGreenWeight ω*((2/ω^2)*(|waveNumber j|/size w.n)))
    (by positivity) (fun x hx => ?_)
  · exact B.trans_eq (by ring)
  · convert meanGreen_shell hω j x hx using 1
    congr 1
    change R x - ((p x - ω^2*(q 0 x) + 2*(q 1 x) - q 0 x - q 2 x) -
      (diffusion ω/2)*(p x+(ω^2+2)*(q 0 x)-2*(q 1 x))) =
      R x - meanGreenExpression ω (p x) (q 0 x) (q 1 x) (q 2 x)
    unfold meanGreenExpression
    ring

/-- The exact Green observable differs from the real integrated replacement by a
term tending to zero uniformly across physical windows. -/
theorem meanGreen_occupation_tendsto {ω T : ℝ} (hω : 0 < ω) (j : ℕ) :
    Tendsto (fun w : MeanWindow ω T => meanWinOcc w (meanReplacementObservable ω j) -
      meanGreenExpression ω (meanWP j 0 w) (meanWQ j 0 w) (meanWQ j 1 w) (meanWQ j 2 w))
      (meanWindows ω T) (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp (meanWindows_size ω T)).const_mul
    (meanGreenWeight ω*(2/ω^2)*|waveNumber j| * T)
  rw [mul_zero] at h
  apply Metric.tendsto_nhds.mpr
  intro e he
  filter_upwards [h.eventually_lt_const he] with w hw
  rw [Real.dist_eq,sub_zero]
  exact (meanGreen_occupation_bound hω j w).trans_lt (by simpa [div_eq_mul_inv] using hw)

end H2Path.Model.ResearchQuestion
