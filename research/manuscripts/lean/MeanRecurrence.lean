import MeanPoissonLimit
import MeanPoissonBounds
import MeanGreen

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace H2Path.Model.ResearchQuestion

theorem meanWQ_recurrence {ω T : ℝ} (hω : 0 < ω) (j : ℕ) (d : ℤ) :
    Tendsto (fun w : MeanWindow ω T => (ω^2+2)*meanWQ j d w -
      meanWQ j (d+1) w-meanWQ j (d-1) w-meanWP j d w) (meanWindows ω T) (𝓝 0) := by
  let a := fun (w : MeanWindow ω T) => meanPhi w.n j
  let σ := fun (w : MeanWindow ω T) => meanShift w.n d
  let B := fun w => meanVirial (a w) (σ w)
  let f (w : MeanWindow ω T) (x : State w.n) := meanPP (a w) (σ w) x +
    meanQQ (a w) (meanShift w.n (d+1)) x + meanQQ (a w) (meanShift w.n (d-1)) x -
    (2+ω^2)*meanQQ (a w) (σ w) x
  have H := mean_window_poisson (C:=2*(2+2/ω^2)*1) hω
    (D:=(2/ω^2)*|waveNumber j|) (by positivity) B f (fun _ => meanVirial_symmetric _ _)
    (fun w => (((continuous_meanPP _ _).add (continuous_meanQQ _ _)).add (continuous_meanQQ _ _)).sub
      (continuous_const.mul (continuous_meanQQ _ _)))
    (fun w x hx => meanVirial_bound hω _ _ x hx (by norm_num : (0:ℝ)≤1) (meanPhi_bound _ _))
    (by
      apply Eventually.of_forall
      intro w x hx
      have hsize : 0 < size w.n := by unfold size; positivity
      have e := meanVirial_generator_bound hω (a w) (σ w) (meanShift_commutes d) x hx
        (div_nonneg (abs_nonneg _) hsize.le) (meanPhi_step w.n j)
      simpa only [f,B,σ,meanShift_trans_next,meanShift_trans_prev,mul_div_assoc] using e)
  have eq (w : MeanWindow ω T) : -meanWinOcc w (f w) = (ω^2+2)*meanWQ j d w -
      meanWQ j (d+1) w-meanWQ j (d-1) w-meanWP j d w := by
    let ht := w.ht.1.trans w.ht.2
    unfold meanWQ meanWP meanWinOcc f
    let p := meanPP (a w) (σ w)
    let q := fun k => meanQQ (a w) (meanShift w.n k)
    have cp : Continuous p := continuous_meanPP _ _
    have cq (k) : Continuous (q k) := continuous_meanQQ _ _
    rw [meanOcc_sub (f:=fun x => p x+q (d+1) x+q (d-1) x)
      (g:=fun x => (2+ω^2)*q d x) hω w.ε w.z ht w.ht
      ((cp.add (cq _)).add (cq _)) (continuous_const.mul (cq _))]
    rw [meanOcc_add (f:=fun x => p x+q (d+1) x) (g:=q (d-1)) hω w.ε w.z ht w.ht
      (cp.add (cq _)) (cq _)]
    rw [meanOcc_add (f:=p) (g:=q (d+1)) hω w.ε w.z ht w.ht cp (cq _),meanOcc_smul]
    dsimp only [a,σ,p,q]
    ring
  simpa only [Pi.neg_apply,eq,neg_zero] using H.neg

theorem meanWP_off {ω T : ℝ} (hω : 0 < ω) (j : ℕ) (d : ℤ) (hd : d≠0) :
    Tendsto (meanWP (ω:=ω) (T:=T) j d) (meanWindows ω T) (𝓝 0) := by
  let a := fun (w : MeanWindow ω T) => meanPhi w.n j
  let σ := fun (w : MeanWindow ω T) => meanShift w.n d
  let B := fun w => meanCrossEnergy ω (a w) (σ w)
  let f (w : MeanWindow ω T) (x : State w.n) := (-(1/4):ℝ)*meanPP (a w) (σ w) x
  have H := mean_window_poisson (C:=3*1) hω (D:=2 * |waveNumber j|) (by positivity) B f
    (fun _ => meanCrossEnergy_symmetric _ _ _) (fun w => continuous_const.mul (continuous_meanPP _ _))
    (fun w x hx => meanCrossEnergy_bound hω _ _ x hx (by norm_num : (0:ℝ)≤1) (meanPhi_bound _ _))
    (by
      filter_upwards [(meanWindows_n ω T).eventually (meanShift_ne_eventually d hd)] with w hne
      intro x hx
      have hsize : 0 < size w.n := by unfold size; positivity
      have e := meanCrossEnergy_generator_bound hω (a w) (σ w) (meanShift_commutes d) hne x hx
        (div_nonneg (abs_nonneg _) hsize.le) (meanPhi_step w.n j)
      simpa only [f,B,neg_mul,sub_neg_eq_add,mul_div_assoc] using e)
  have eq (w : MeanWindow ω T) : (-4:ℝ)*meanWinOcc w (f w) = meanWP j d w := by
    unfold meanWinOcc f
    rw [meanOcc_smul]
    change -4*(-(1/4)*meanWP j d w) = meanWP j d w
    ring
  simpa only [eq,mul_zero] using H.const_mul (-4)

theorem meanWQ_green {ω T : ℝ} (hω : 0 < ω) (hT : 0 ≤ T) (j : ℕ) (d : ℤ) :
    Tendsto (fun w : MeanWindow ω T => meanWQ j d w - pinGreen ω d*meanWP j 0 w)
      (meanWindows ω T) (𝓝 0) := by
  apply mean_green_inversion (C:=(2/ω^2)*T) (C':=2*T) hω (meanWQ j) (meanWP j) _ _
    (meanWQ_recurrence hω j) (meanWP_off hω j) d
  · intro k
    apply Eventually.of_forall
    intro w
    apply meanOcc_bound hT w.ht w.hz (by positivity)
    intro x hx
    simpa only [mul_one] using meanQQ_bound hω _ (meanShift w.n k) x hx (by norm_num : (0:ℝ)≤1) (meanPhi_bound w.n j)
  · apply Eventually.of_forall
    intro w
    apply meanOcc_bound hT w.ht w.hz (by norm_num : (0:ℝ)≤2)
    intro x hx
    simpa only [mul_one] using meanPP_bound hω _ (meanShift w.n 0) x hx (by norm_num : (0:ℝ)≤1) (meanPhi_bound w.n j)

end H2Path.Model.ResearchQuestion
