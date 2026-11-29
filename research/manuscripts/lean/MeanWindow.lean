import MeanOccupation
import MeanShift
import MeanCorrelations
import MeanVolterraFourier

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace H2Path.Model.ResearchQuestion

/-- The filter below retains every positive scale, shell state and observation
time at a given size. Its only limiting variable is chain length. -/
structure MeanWindow (ω T : ℝ) where
  n : ℕ
  ε : ℝ
  he : 0 < ε
  z : State n
  hz : totalEnergy ω z = size n
  t : ℝ
  ht : t ∈ Icc 0 T

def meanWindows (ω T : ℝ) : Filter (MeanWindow ω T) :=
  Filter.comap MeanWindow.n atTop

def meanPhi (n j : ℕ) (i : Site n) : ℝ := trigTest j ((i.val:ℝ)/size n)

def meanWinOcc {ω T} (w : MeanWindow ω T) (f : State w.n → ℝ) : ℝ :=
  meanOcc ω w.ε w.z T (w.ht.1.trans w.ht.2) w.t f

def meanWQ {ω T} (j : ℕ) (d : ℤ) (w : MeanWindow ω T) : ℝ :=
  meanWinOcc w (meanQQ (meanPhi w.n j) (meanShift w.n d))

def meanWP {ω T} (j : ℕ) (d : ℤ) (w : MeanWindow ω T) : ℝ :=
  meanWinOcc w (meanPP (meanPhi w.n j) (meanShift w.n d))

theorem meanWindows_n (ω T : ℝ) : Tendsto MeanWindow.n (meanWindows ω T) atTop :=
  tendsto_comap

theorem meanWindows_size (ω T : ℝ) :
    Tendsto (fun w : MeanWindow ω T => size w.n) (meanWindows ω T) atTop := by
  have h : Tendsto size atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop (3:ℝ) tendsto_natCast_atTop_atTop
  exact h.comp (meanWindows_n ω T)

theorem meanWindows_uniform {ω T : ℝ} {f : MeanWindow ω T → ℝ}
    (hf : Tendsto f (meanWindows ω T) (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ (ε : ℝ) (he : 0 < ε) (z : State n) (hz : totalEnergy ω z = size n)
      (t : ℝ) (ht : t ∈ Icc 0 T), |f ⟨n,ε,he,z,hz,t,ht⟩| ≤ δ := by
  have h := ((continuous_abs.continuousAt.tendsto.comp hf).eventually_lt_const
    (show |(0:ℝ)| < δ by simpa using hδ))
  obtain ⟨s,hs,hsub⟩ := Filter.mem_comap.mp h
  filter_upwards [hs] with n hn ε he z hz t ht
  exact le_of_lt (hsub (a:=⟨n,ε,he,z,hz,t,ht⟩) hn)

theorem meanPhi_bound (n j : ℕ) (i : Site n) : |meanPhi n j i| ≤ 1 := trig_le_one _ _

theorem meanPhi_step (n j : ℕ) (i : Site n) :
    |meanPhi n j (next i)-meanPhi n j i| ≤ |waveNumber j|/size n := by
  have hp : 0 < size n := by unfold size; positivity
  apply (le_div_iff₀ hp).mpr
  have h := oscModeWeight_abs_le n j i
  rw [oscModeWeight,abs_mul,abs_of_pos hp,mul_comm] at h
  exact h

theorem meanShift_trans_next {n} (d : ℤ) :
    (meanShift n d).trans meanNext = meanShift n (d+1) := by
  apply Equiv.ext; intro i
  exact (meanShift_succ d i).symm

theorem meanShift_trans_prev {n} (d : ℤ) :
    (meanShift n d).trans meanNext.symm = meanShift n (d-1) := by
  apply Equiv.ext; intro i
  exact (meanShift_pred d i).symm

end H2Path.Model.ResearchQuestion
