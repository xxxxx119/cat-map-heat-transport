import OscPathDecomposition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace H2Path.Model.ResearchQuestion

open private osc_site_step osc_prev_step from OscModes
open private modePhase trig_as_sin from H2Analysis.InitialModes

def meanModeAverage (n j : ℕ) (v : Site n → ℝ) : ℝ :=
  (∑ i, trigTest j ((i.val : ℝ)/size n)*v i)/size n

def meanModeU {n : ℕ} (ω : ℝ) (j : ℕ) (x : State n) : ℝ := meanModeAverage n j (oscLocalU ω x)

def meanReplacementObservable {n : ℕ} (ω : ℝ) (j : ℕ) (x : State n) : ℝ :=
  meanModeAverage n j (fun i => oscLocalU ω x i - diffusion ω*energyAt ω x i)

def meanModeEigenvalue (n j : ℕ) := (size n)^2*(2-2*Real.cos (waveNumber j/size n))

theorem meanReplacementObservable_eq {n} (ω : ℝ) (j : ℕ) (x : State n) :
    meanReplacementObservable ω j x = meanModeU ω j x - diffusion ω*observe ω x (trigTest j) := by
  unfold meanReplacementObservable meanModeU meanModeAverage observe
  simp only [mul_sub,Finset.sum_sub_distrib,sub_div,mul_div_assoc']
  congr 1
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem continuous_meanModeU {n} (ω : ℝ) (j : ℕ) : Continuous (meanModeU (n:=n) ω j) := by
  unfold meanModeU meanModeAverage oscLocalU oscBond
  fun_prop

theorem continuous_meanReplacementObservable {n} (ω : ℝ) (j : ℕ) :
    Continuous (meanReplacementObservable (n:=n) ω j) := by
  simp_rw [show meanReplacementObservable (n:=n) ω j = fun x => meanModeU ω j x -
    diffusion ω*observe ω x (trigTest j) by funext; apply meanReplacementObservable_eq]
  apply (continuous_meanModeU ω j).sub
  unfold observe energyAt
  fun_prop

theorem meanModeWeight_diff {n} (j : ℕ) (i : Site n) :
    oscModeWeight n j (prev i) - oscModeWeight n j i =
      size n*(2-2*Real.cos (waveNumber j/size n))*trigTest j ((i.val:ℝ)/size n) := by
  simp only [oscModeWeight,next_prev,osc_site_step _ (trig_periodic j) i,
    osc_prev_step _ (trig_periodic j) i,trig_as_sin]
  let x := (i.val:ℝ)/size n
  let N := size n
  let k := waveNumber j
  let p := modePhase j
  change N*(Real.sin (k*x+p)-Real.sin (k*(x-1/N)+p)) -
    N*(Real.sin (k*(x+1/N)+p)-Real.sin (k*x+p)) = N*(2-2*Real.cos (k/N))*Real.sin (k*x+p)
  rw [show k*(x-1/N)+p=(k*x+p)-k/N by ring,show k*(x+1/N)+p=(k*x+p)+k/N by ring,
    Real.sin_add (k*x+p) (k/N),Real.sin_sub (k*x+p) (k/N)]
  ring

theorem oscWeightedU_mode_eigenvalue {n} (ω : ℝ) (j : ℕ) (x : State n) :
    oscWeightedU ω (oscModeWeight n j) x = meanModeEigenvalue n j * meanModeU ω j x := by
  let a := oscModeWeight n j
  let u := oscLocalU ω x
  have shift := Equiv.sum_comp (⟨prev,next,next_prev,prev_next⟩ : Site n ≃ Site n)
    (fun i => a i*u (next i))
  change ∑ i, a (prev i)*u (next (prev i)) = ∑ i, a i*u (next i) at shift
  simp only [next_prev] at shift
  have split : oscWeightedU ω a x = ∑ i, (a (prev i)-a i)*u i := by
    change ∑ i, a i*(u (next i)-u i) = _
    simp only [mul_sub,sub_mul,Finset.sum_sub_distrib,shift]
  change oscWeightedU ω a x = _
  rw [split]
  simp only [a,meanModeWeight_diff,mul_assoc,← Finset.mul_sum,meanModeEigenvalue,meanModeU,meanModeAverage]
  have hN : size n ≠ 0 := by unfold size; positivity
  dsimp only [u]
  field_simp

theorem meanModeEigenvalue_nonneg (n j : ℕ) : 0 ≤ meanModeEigenvalue n j :=
  mul_nonneg (sq_nonneg _) (by linarith [Real.cos_le_one (waveNumber j/size n)])

theorem meanModeEigenvalue_le (n j : ℕ) : meanModeEigenvalue n j ≤ (waveNumber j)^2 := by
  let N := size n
  let k := waveNumber j
  have hn : N ≠ 0 := by dsimp [N,size]; positivity
  have h : 2-2*Real.cos (k/N) ≤ (k/N)^2 := by linarith [Real.one_sub_sq_div_two_le_cos (x:=k/N)]
  change N^2*(2-2*Real.cos (k/N)) ≤ k^2
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg N)).trans_eq (by field_simp)

theorem meanModeEigenvalue_tendsto (j : ℕ) :
    Tendsto (fun n => meanModeEigenvalue n j) atTop (𝓝 ((waveNumber j)^2)) := by
  let k := waveNumber j
  have e (n : ℕ) : meanModeEigenvalue n j = k^2*(Real.sinc ((k/2)/size n))^2 := by
    let N := size n
    have hn : N ≠ 0 := by dsimp [N,size]; positivity
    by_cases hk : k = 0
    · simp [meanModeEigenvalue,← show k = waveNumber j from rfl,hk]
    have hh : (k/2)/N ≠ 0 := by positivity
    have trig := Real.sin_sq_eq_half_sub ((k/2)/N)
    rw [show 2*((k/2)/N) = k/N by ring] at trig
    change N^2*(2-2*Real.cos (k/N)) = k^2*Real.sinc ((k/2)/N)^2
    rw [Real.sinc_of_ne_zero hh,div_pow,trig]
    field_simp
  have hs : Tendsto size atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop (3:ℝ) tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun n => (k/2)/size n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hs
  simp_rw [e]
  simpa only [Real.sinc_zero,one_pow,mul_one,Function.comp_apply,k] using
    (tendsto_const_nhds (x:=k^2)).mul ((Real.continuous_sinc.continuousAt.tendsto.comp hd).pow 2)

end H2Path.Model.ResearchQuestion
