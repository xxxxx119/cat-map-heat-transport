import H2Analysis.Derivative
import Mathlib.Tactic.Linarith

noncomputable section
open Filter Set
open scoped Topology

namespace H2Path.Model

/-- Product through exactly k cells with each duration clipped at physical time s. -/
def cellPrefix {n : ℕ} (ω ε : ℝ) (w : Sample n) (s : ℝ) : ℕ → State n
  | 0 => w.1
  | k+1 => cellFlow (cellGenerator ω ε w.2.1 k) (elapsed w.2.2 ε s k)
      (cellPrefix ω ε w s k)

theorem cellPrefix_eq_fold {n : ℕ} (ω ε : ℝ) (w : Sample n) (s : ℝ) (k : ℕ) :
    cellPrefix ω ε w s k = (List.range k).foldl
      (fun z j => cellFlow (cellGenerator ω ε w.2.1 j) (elapsed w.2.2 ε s j) z) w.1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.range_succ, cellPrefix, ih]

theorem catState_eq_prefix {n : ℕ} (ω ε : ℝ) (w : Sample n) (s : ℝ) :
    catState ω ε w s = cellPrefix ω ε w s (⌊w.2.2 + s / ε⌋₊ + 1) :=
  (cellPrefix_eq_fold ω ε w s _).symm

theorem elapsed_after {σ ε s : ℝ} (hε : 0 < ε) (k : ℕ) (hk : ⌊σ + s/ε⌋₊ < k) :
    elapsed σ ε s k = 0 := by
  have hc : σ+s/ε < (k:ℝ) := (Nat.floor_lt' (by omega)).mp hk
  have hu : s / ε ≤ k-σ := by linarith
  have hu' := (div_le_iff₀ hε).mp hu
  rw [mul_comm] at hu'
  unfold elapsed
  exact max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans (hu'.trans (le_max_right _ _))))

theorem fixed_prefix_eq_catState {n : ℕ} (ω : ℝ) {ε : ℝ} (hε : 0 < ε)
    (w : Sample n) (s : ℝ) {K : ℕ} (hK : ⌊w.2.2 + s/ε⌋₊ + 1 ≤ K) :
    cellPrefix ω ε w s K = catState ω ε w s := by
  rw [catState_eq_prefix]
  induction K, hK using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [cellPrefix, elapsed_after hε k (by omega), cellFlow_zero, ih]

theorem continuous_cellPrefix_time {n : ℕ} (ω ε : ℝ) (w : Sample n) (k : ℕ) :
    Continuous (fun t => cellPrefix ω ε w t k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    let A := cellGeneratorCLM ω ε w.2.1 k
    have hop : Continuous (fun d : ℝ => NormedSpace.exp (d • A)) :=
      continuous_iff_continuousAt.mpr fun d => (hasDerivAt_exp_smul_const' A d).continuousAt
    have hlen : Continuous (fun t : ℝ => elapsed w.2.2 ε t k) :=
      continuous_const.max ((continuous_id.min continuous_const).sub continuous_const)
    change Continuous (fun t => cellFlow A (elapsed w.2.2 ε t k) (cellPrefix ω ε w t k))
    simp_rw [cellFlow_eq_operatorExp]
    exact (hop.comp hlen).clm_apply ih

/-- All raw clock representatives are allowed in this topological lemma. -/
theorem continuous_catState_time {n : ℕ} (ω : ℝ) {ε : ℝ} (hε : 0 < ε) (w : Sample n) :
    Continuous (catState ω ε w) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  let K := ⌊w.2.2 + (s+1)/ε⌋₊ + 1
  apply (continuous_cellPrefix_time ω ε w K).continuousAt.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds (show s < s+1 by linarith)] with t ht
  apply (fixed_prefix_eq_catState ω hε w t ?_).symm
  exact Nat.add_le_add_right (Nat.floor_le_floor (add_le_add_right
    (div_le_div_of_nonneg_right ht.le hε.le) w.2.2)) 1

private theorem elapsed_completed {σ ε t : ℝ} (hε : 0 < ε) {j : ℕ}
    (h : (j:ℝ)+1 ≤ σ + t/ε) :
    elapsed σ ε t j =
      max 0 (ε*((j:ℝ)+1-σ) - max 0 (ε*((j:ℝ)-σ))) := by
  have h' := (le_div_iff₀ hε).mp (show (j:ℝ)+1-σ ≤ t/ε by linarith)
  rw [mul_comm] at h'
  simp [elapsed,min_eq_right h']

private theorem prefix_completed {n : ℕ} (ω : ℝ) {ε : ℝ} (hε : 0 < ε)
    (w : Sample n) (t s : ℝ) (k : ℕ)
    (ht : (k:ℝ) ≤ w.2.2 + t/ε) (hs : (k:ℝ) ≤ w.2.2 + s/ε) :
    cellPrefix ω ε w t k = cellPrefix ω ε w s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    push_cast at ht hs
    rw [cellPrefix,cellPrefix,elapsed_completed hε ht,elapsed_completed hε hs,
      ih (by linarith) (by linarith)]

private theorem elapsed_current {σ ε s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s)
    (k : ℕ) (hl : (k:ℝ) ≤ σ+s/ε) (hu : σ+s/ε ≤ k+1) :
    elapsed σ ε s k = s - max 0 (ε*((k:ℝ)-σ)) := by
  have hl' := (le_div_iff₀ hε).mp (show (k:ℝ)-σ ≤ s/ε by linarith)
  have hu' := (div_le_iff₀ hε).mp (show s/ε ≤ (k:ℝ)+1-σ by linarith)
  rw [mul_comm] at hl' hu'
  simp [elapsed,min_eq_left hu',max_eq_right (sub_nonneg.mpr (max_le hs hl'))]

/-- Away from switching times, the whole path solves the physical vector ODE. -/
theorem catState_hasDerivAt {n : ℕ} (ω : ℝ) {ε : ℝ} (hε : 0 < ε)
    (w : Sample n) (hσ : w.2.2 ∈ unitInterval) (s : ℝ) (hs : 0 < s)
    (hsw : ∀ j : ℕ, w.2.2+s/ε ≠ (j:ℝ)) :
    HasDerivAt (catState ω ε w)
      (cellGenerator ω ε w.2.1 ⌊w.2.2+s/ε⌋₊ (catState ω ε w s)) s := by
  let k := ⌊w.2.2+s/ε⌋₊
  let a := max 0 (ε*((k:ℝ)-w.2.2))
  let z := cellPrefix ω ε w s k
  let g := cellGenerator ω ε w.2.1 k
  have hnon : 0 ≤ w.2.2+s/ε := add_nonneg hσ.1 (div_nonneg hs.le hε.le)
  have hleft : (k:ℝ) < w.2.2+s/ε := lt_of_le_of_ne (Nat.floor_le hnon) (Ne.symm (hsw k))
  have hright : w.2.2+s/ε < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hc : Continuous (fun t : ℝ => w.2.2+t/ε) := continuous_const.add (continuous_id.div_const ε)
  have heq : catState ω ε w =ᶠ[𝓝 s] fun t => cellFlow g (t-a) z := by
    filter_upwards [eventually_gt_nhds hs, hc.continuousAt.eventually_const_lt hleft,
      hc.continuousAt.eventually_lt_const hright] with t ht hl hu
    have hf : ⌊w.2.2+t/ε⌋₊ = k := (Nat.floor_eq_iff
      (add_nonneg hσ.1 (div_nonneg ht.le hε.le))).mpr ⟨hl.le,hu⟩
    rw [catState_eq_prefix, hf, cellPrefix, elapsed_current hε ht.le k hl.le hu.le,
      prefix_completed ω hε w t s k hl.le hleft.le]
  have hd := (frozenCell_hasDerivAt ω ε w.2.1 k z (s-a)).scomp s
    ((hasDerivAt_id s).sub_const a)
  have h' : HasDerivAt (fun t => cellFlow g (t-a) z) (g (cellFlow g (s-a) z)) s := by
    simpa [g, Function.comp_def] using hd
  change HasDerivAt _ (g (catState ω ε w s)) s
  rw [heq.eq_of_nhds]
  exact h'.congr_of_eventuallyEq heq

theorem catState_satisfiesCatIVP {n : ℕ} (ω : ℝ) {ε : ℝ} (hε : 0 < ε)
    (w : Sample n) (hσ : w.2.2 ∈ unitInterval) :
    satisfiesCatIVP ω ε w (catState ω ε w) := by
  refine ⟨catState_zero ω ε w hσ, (continuous_catState_time ω hε w).continuousOn, ?_⟩
  intro s hs hsw i d
  have h := catState_hasDerivAt ω hε w hσ s hs hsw
  let g := cellGenerator ω ε w.2.1 ⌊w.2.2+s/ε⌋₊
  have probe (ℓ : State n →L[ℝ] ℝ) :
      derivativeAt (fun t => ℓ (catState ω ε w t)) (ℓ (g (catState ω ε w s))) s := by
    have hp := ℓ.hasFDerivAt.comp_hasDerivAt s h
    simpa [derivativeAt, g, Function.comp_def, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      hp.tendsto_slope_zero
  let coord : Field n →L[ℝ] ℝ := (ContinuousLinearMap.proj d : Plane →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i : Field n →L[ℝ] Plane)
  exact ⟨probe (coord.comp (ContinuousLinearMap.fst ℝ (Field n) (Field n))),
    probe (coord.comp (ContinuousLinearMap.snd ℝ (Field n) (Field n)))⟩

end H2Path.Model

