import H2Analysis.InitialModes
import HeatVarianceConversion
import H2Analysis.Energy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace H2Path.Model.ResearchQuestion
open private modePhase trig_as_sin from H2Analysis.InitialModes

def oscModeWeight (n j : ℕ) (i : Site n) : ℝ :=
  size n * (trigTest j ((↑(next i).val : ℝ)/size n) - trigTest j ((↑i.val : ℝ)/size n))

private theorem osc_site_step {n} (f : ℝ → ℝ) (hf : unitPeriodic f) (i : Site n) :
    f ((↑(next i).val : ℝ)/size n) = f ((↑i.val : ℝ)/size n + 1/size n) := by
  have hp : 0 < size n := by unfold size; positivity
  by_cases h : i.val+1 < n+3
  · simp [next,Nat.mod_eq_of_lt h,Nat.cast_add,add_div]
  · have hi := i.isLt
    have he : i.val+1 = n+3 := by omega
    have hx : (↑i.val : ℝ)/size n + 1/size n = 1 := by
      rw [← add_div,div_eq_one_iff_eq hp.ne']
      unfold size
      exact_mod_cast he
    rw [hx]
    simpa [next,he] using (hf 0).symm

private theorem osc_prev_step {n} (f : ℝ → ℝ) (hf : unitPeriodic f) (i : Site n) :
    f ((↑(prev i).val : ℝ)/size n) = f ((↑i.val : ℝ)/size n - 1/size n) := by
  have h := osc_site_step (fun x => f (x-1/size n))
    (fun x => by change f (x+1-1/size n) = f (x-1/size n); rw [show x+1-1/size n=x-1/size n+1 by ring,hf]) (prev i)
  simpa only [next_prev,add_sub_cancel_right] using h.symm

theorem oscModeWeight_abs_le (n j : ℕ) (i : Site n) : |oscModeWeight n j i| ≤ |waveNumber j| := by
  let N := size n
  let x : ℝ := i.val/N
  let v := waveNumber j
  have hp : 0 < N := by dsimp [N,size]; positivity
  rw [oscModeWeight,osc_site_step _ (trig_periodic j)]
  simp_rw [trig_as_sin]
  change |N * (Real.sin (v*(x+1/N)+_) - Real.sin (v*x+_))| ≤ |v|
  rw [abs_mul,abs_of_pos hp]
  calc
    _ ≤ N * |(v*(x+1/N)+modePhase j) - (v*x+modePhase j)| :=
      mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) hp.le
    _ = |v| := by rw [show v*(x+1/N)+modePhase j - (v*x+modePhase j) = v/N by ring,abs_div,abs_of_pos hp]; field_simp

theorem oscModeWeight_delta (n j : ℕ) (i : Site n) :
    |oscModeWeight n j i - oscModeWeight n j (prev i)| ≤ (waveNumber j)^2 / size n := by
  let N := size n
  let v := waveNumber j
  let x : ℝ := i.val/N
  let y := v*x + modePhase j
  let d := v/N
  have hp : 0 < N := by dsimp [N,size]; positivity
  simp only [oscModeWeight,next_prev,osc_site_step _ (trig_periodic j) i,osc_prev_step _ (trig_periodic j) i,trig_as_sin]
  change |N*(Real.sin (v*(x+1/N)+modePhase j)-Real.sin y) -
    N*(Real.sin y-Real.sin (v*(x-1/N)+modePhase j))| ≤ v^2/N
  rw [show v*(x+1/N)+modePhase j = y+d by dsimp [y,d]; ring,
    show v*(x-1/N)+modePhase j = y-d by dsimp [y,d]; ring,Real.sin_add,Real.sin_sub]
  rw [show N*(Real.sin y*Real.cos d+Real.cos y*Real.sin d-Real.sin y)-
    N*(Real.sin y-(Real.sin y*Real.cos d-Real.cos y*Real.sin d)) =
    (N*2)*Real.sin y*(Real.cos d-1) by ring]
  have hb : |Real.cos d-1| ≤ d^2/2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
    linarith [Real.one_sub_sq_div_two_le_cos (x:=d)]
  rw [abs_mul,abs_mul,abs_of_pos (show 0 < N*2 by positivity)]
  calc
    _ ≤ (N*2)*1*(d^2/2) := by gcongr; exact Real.abs_sin_le_one _
    _ = _ := by dsimp [d]; field_simp

theorem oscModeWeight_const (n : ℕ) (i : Site n) : oscModeWeight n 0 i = 0 := by
  simp [oscModeWeight,trigTest,waveNumber]

end H2Path.Model.ResearchQuestion
