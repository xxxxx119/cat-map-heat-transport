import MeanWindow
import MeanPairBounds

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace H2Path.Model.ResearchQuestion

theorem meanOcc_sub {n} {ω : ℝ} (hω : 0 < ω) (ε : ℝ) (z : State n) {T t : ℝ}
    (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) {f g : State n → ℝ} (hf : Continuous f) (hg : Continuous g) :
    meanOcc ω ε z T hT t (fun x => f x-g x) = meanOcc ω ε z T hT t f-meanOcc ω ε z T hT t g :=
  (meanOccLinear hω ε z T hT ht).map_sub (⟨f,hf⟩ : C(State n,ℝ)) ⟨g,hg⟩

theorem mean_window_poisson {ω T C D : ℝ} (hω : 0 < ω) (hD : 0 ≤ D)
    (B : (w : MeanWindow ω T) → BilinearForm w.n)
    (f : (w : MeanWindow ω T) → State w.n → ℝ)
    (hs : ∀ w x y, B w x y = B w y x) (hf : ∀ w, Continuous (f w))
    (hb : ∀ w x, totalEnergy ω x = size w.n → |quadraticValue (B w) x| ≤ C)
    (hgen : ∀ᶠ w in meanWindows ω T, ∀ x, totalEnergy ω x = size w.n →
      |quadraticGenerator ω (B w) x-f w x| ≤ D/size w.n) :
    Tendsto (fun w => meanWinOcc w (f w)) (meanWindows ω T) (𝓝 0) := by
  have hsize := meanWindows_size ω T
  have h1 : Tendsto (fun w : MeanWindow ω T => 2*C/(size w.n)^2) (meanWindows ω T) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hsize.atTop_pow₀ (by decide : 2 ≠ 0))
  have h2 : Tendsto (fun w : MeanWindow ω T => D/size w.n) (meanWindows ω T) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsize
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (g:=fun w : MeanWindow ω T => 2*C/(size w.n)^2+(D/size w.n)*T)
    (.of_forall fun _ => norm_nonneg _) ?_ (by simpa using h1.add (h2.mul_const T))
  filter_upwards [hgen] with w hw
  have hp : 0 < size w.n := by unfold size; positivity
  have ht := w.ht.1.trans w.ht.2
  have hG := meanOcc_dynkin_bound hω w.he w.z ht w.ht w.hz (B w) (hs w) (hb w)
  have hE := meanOcc_bound (ε:=w.ε) ht w.ht w.hz (div_nonneg hD hp.le) hw
  rw [meanOcc_sub hω w.ε w.z ht w.ht (continuous_quadraticGenerator ω (B w)) (hf w)] at hE
  change |meanOcc ω w.ε w.z T ht w.t (f w)| ≤ _
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hG).1,(abs_le.mp hE).2],
    by linarith [(abs_le.mp hG).2,(abs_le.mp hE).1]⟩

theorem continuous_meanQQ {n} (a : Site n → ℝ) (σ : Equiv.Perm (Site n)) :
    Continuous (meanQQ a σ) := by unfold meanQQ meanPair meanSiteSum; fun_prop

theorem continuous_meanPP {n} (a : Site n → ℝ) (σ : Equiv.Perm (Site n)) :
    Continuous (meanPP a σ) := by unfold meanPP meanPair meanSiteSum; fun_prop

end H2Path.Model.ResearchQuestion
