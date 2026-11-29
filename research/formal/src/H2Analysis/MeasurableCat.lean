import H2Analysis.Glued
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.Normed.Group.FunctionSeries

noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace H2Path.Model

set_option maxHeartbeats 1400000

/-- The original cat orbit is a Borel function of its two real representatives. -/
theorem measurable_catMap : Measurable catMap := by
  apply Measurable.of_eval
  intro d
  by_cases hd : d = 0 <;> simp only [catMap, hd, ite_true, ite_false] <;> fun_prop

private theorem measurable_cellGenerator_apply {n : ℕ} {U : Type*} [MeasurableSpace U]
    (ω ε : ℝ) (k : ℕ) (y : U → Field n) (z : U → State n)
    (hy : Measurable y) (hz : Measurable z) :
    Measurable fun u => cellGenerator ω ε (y u) k (z u) := by
  apply Measurable.prodMk hz.snd
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro d
  have hyi : Measurable fun u => y u i := (measurable_pi_apply i).comp hy
  have hc : Measurable fun u => (catMap^[k]) (y u i) :=
    (measurable_catMap.iterate k).comp hyi
  have hh : Measurable fun u => observable ((catMap^[k]) (y u i)) := by
    have ho : Measurable observable := by unfold observable; fun_prop
    exact ho.comp hc
  by_cases hd : d = 0 <;> simp only [quarterTurn, hd, ite_true, ite_false] <;>
    fun_prop

/-- Measurability in the site fields, duration and incoming state, with a fixed cell index. -/
theorem measurable_cellFlow_apply {n : ℕ} {U : Type*} [MeasurableSpace U]
    (ω ε : ℝ) (k : ℕ) (y : U → Field n) (d : U → ℝ) (z : U → State n)
    (hy : Measurable y) (hd : Measurable d) (hz : Measurable z) :
    Measurable fun u => cellFlow (cellGenerator ω ε (y u) k) (d u) (z u) := by
  have hi (j : ℕ) : Measurable fun u => ((cellGenerator ω ε (y u) k)^[j]) (z u) := by
    induction j with
    | zero => simpa using hz
    | succ j ih =>
      simp only [Function.iterate_succ_apply']
      exact measurable_cellGenerator_apply ω ε k y _ hy ih
  let term (j : ℕ) (u : U) := ((d u)^j / (j.factorial : ℝ)) •
    ((cellGenerator ω ε (y u) k)^[j]) (z u)
  have ht (j : ℕ) : Measurable (term j) := (continuous_smul (M := ℝ) (X := State n)).measurable.comp (((hd.pow_const j).div_const _).prodMk (hi j))
  apply measurable_of_tendsto_metrizable (f := fun m u => ∑ j ∈ Finset.range m, term j u)
  · intro m
    exact Finset.measurable_sum _ (fun j _ => ht j)
  · apply tendsto_pi_nhds.mpr
    intro u
    exact (cellFlow_hasSum ω ε (y u) k (d u) (z u)).tendsto_sum_nat

/-- Joint Borel measurability covers the full original sample (including the common clock)
and physical time, with no support or independence restriction. -/
theorem measurable_catState {n : ℕ} (ω ε : ℝ) :
    Measurable fun x : Sample n × ℝ => catState ω ε x.1 x.2 := by
  let F (k : ℕ) (x : Sample n × ℝ) := cellPrefix (n := n) ω ε x.1 x.2 k
  let Y (x : Sample n × ℝ) := x.1.2.1
  let D (k : ℕ) (x : Sample n × ℝ) := elapsed x.1.2.2 ε x.2 k
  have hy : Measurable Y := measurable_fst.snd.fst
  have hd (k : ℕ) : Measurable (D k) := by unfold D elapsed; fun_prop
  have hF (k : ℕ) : Measurable (F k) := by
    induction k with
    | zero => exact measurable_fst.fst
    | succ k ih =>
      change Measurable fun x => cellFlow (n := n) (cellGenerator ω ε (Y x) k) (D k x) (F k x)
      exact measurable_cellFlow_apply (n := n) ω ε k Y (D k) (F k) hy (hd k) ih
  let count (x : Sample n × ℝ) := ⌊x.1.2.2 + x.2 / ε⌋₊ + 1
  have hn : Measurable count := by unfold count; fun_prop
  have hindexed : Measurable fun v : ℕ × (Sample n × ℝ) => F v.1 v.2 :=
    measurable_from_prod_countable_right (f := fun v : ℕ × (Sample n × ℝ) => F v.1 v.2) hF
  simp only [catState_eq_prefix]
  exact hindexed.comp (hn.prodMk measurable_id)

/-- The weighted discrepancy is continuous jointly in macroscopic time and the chain state.
The deterministic geometric weights dominate each clipped Fourier test, on the entire state space. -/
theorem continuous_heatDistance {n : ℕ} (ω : ℝ) (ρ : ProbabilityMeasure ℝ) :
    Continuous fun p : ℝ × State n => heatDistance ω ρ p.1 p.2 := by
  unfold heatDistance
  apply continuous_tsum (u := fun j : ℕ => (1/2 : ℝ)^(j+1))
  · intro j
    unfold observe energyAt heatMode
    fun_prop
  · simpa only [pow_succ] using summable_geometric_two.mul_right (1/2 : ℝ)
  · intro j p
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)
    · exact mul_nonneg (by positivity) (le_min (by norm_num) (abs_nonneg _))

/-- A continuous time path exceeds a strict threshold on an interval exactly when
it does so on a deterministic countable dense subset. -/
private theorem measurableSet_exists_Icc {Ω : Type*} [MeasurableSpace Ω]
    (F : Ω → ℝ → ℝ) (T δ : ℝ) (hct : ∀ w, Continuous (F w))
    (hB : ∀ t, Measurable fun w => F w t) :
    MeasurableSet {w | ∃ t ∈ Set.Icc 0 T, δ < F w t} := by
  classical
  by_cases hT : 0 ≤ T
  · let I := Set.Icc (0 : ℝ) T
    let _ : Nonempty I := ⟨⟨0, le_rfl, hT⟩⟩
    obtain ⟨seq, hseq⟩ := TopologicalSpace.exists_dense_seq I
    have heq : {w | ∃ t ∈ Set.Icc 0 T, δ < F w t} = ⋃ k : ℕ, {w | δ < F w (seq k).val} := by
      ext w
      constructor
      · rintro ⟨t, ht, hd⟩
        have ho : IsOpen {u : I | δ < F w u} := isOpen_lt continuous_const ((hct w).comp continuous_subtype_val)
        obtain ⟨k,hk⟩ := hseq.exists_mem_open ho ⟨⟨t,ht⟩, hd⟩
        exact Set.mem_iUnion.mpr ⟨k,hk⟩
      · intro h
        obtain ⟨k,hk⟩ := Set.mem_iUnion.mp h
        exact ⟨(seq k).val, (seq k).property, hk⟩
    rw [heq]
    exact MeasurableSet.iUnion (fun k => measurableSet_lt measurable_const (hB (seq k).val))
  · simp [Set.Icc_eq_empty hT]

attribute [local irreducible] heatDistance catState

/-- The full trajectory is a Borel random element for the compact-open topology
on continuous paths in the finite-dimensional state space. -/
theorem measurable_catPath {n : ℕ} (ω : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Measurable (fun w : Sample n =>
      (⟨catState ω ε w, continuous_catState_time ω hε w⟩ : ContinuousMap ℝ (State n))) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  have hm : Measurable fun w : Sample n => (w,s) := measurable_id.prodMk measurable_const
  exact (measurable_catState (n := n) ω ε).comp hm

/-- Borel measurability of the original time-uniform discrepancy event, for every
raw sample, including clocks outside the support of the legal laws. -/
theorem measurableSet_badEvent {n : ℕ} (ω : ℝ) {ε : ℝ} (hε : 0 < ε)
    (T δ : ℝ) (ρ : ProbabilityMeasure ℝ) : MeasurableSet (badEvent (n := n) ω ε T δ ρ) := by
  let F (w : Sample n) (t : ℝ) := heatDistance (n := n) ω ρ t (catState ω ε w ((size n)^2 * t))
  change MeasurableSet {w | ∃ t ∈ Set.Icc 0 T, δ < F w t}
  apply measurableSet_exists_Icc F T δ
  · intro w
    have ht : Continuous fun t : ℝ => (size n)^2 * t := continuous_const.mul continuous_id
    have hc : Continuous fun t : ℝ => catState (n := n) ω ε w ((size n)^2 * t) :=
      (continuous_catState_time (n := n) ω hε w).comp ht
    have hp := (continuous_heatDistance (n := n) ω ρ).comp (continuous_id.prodMk hc)
    exact hp
  · intro t
    have hm : Measurable fun w : Sample n => (w, (size n)^2 * t) := measurable_id.prodMk measurable_const
    have hc : Measurable fun w : Sample n => catState (n := n) ω ε w ((size n)^2 * t) :=
      (measurable_catState (n := n) ω ε).comp hm
    have hp := (continuous_heatDistance (n := n) ω ρ).measurable.comp
      ((measurable_const (a := t)).prodMk hc)
    exact hp

end H2Path.Model

