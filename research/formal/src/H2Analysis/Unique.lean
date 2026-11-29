import H2Analysis.Derivative
import H2Analysis.Energy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
open Set Filter
open scoped Topology

namespace H2Path.Model

private theorem deriv_of_slope {f : ℝ → ℝ} {v x : ℝ} (h : derivativeAt f v x) :
    HasDerivAt f v x := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  simpa [derivativeAt, smul_eq_mul, div_eq_mul_inv, mul_comm] using h

/-- Vector equation obtained by assembling the coordinate equations in the IVP. -/
theorem satisfiesCatIVP.hasDerivAt {n : ℕ} {ω ε : ℝ} {w : Sample n}
    {z : ℝ → State n} (h : satisfiesCatIVP ω ε w z) {s : ℝ} (hs : 0 < s)
    (hreg : ∀ k : ℕ, w.2.2 + s/ε ≠ (k : ℝ)) :
    HasDerivAt z (cellGenerator ω ε w.2.1 ⌊w.2.2+s/ε⌋₊ (z s)) s := by
  have hp := h.2.2 s hs hreg
  exact (hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mpr fun d => deriv_of_slope (hp i d).1)).prodMk
    (hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mpr fun d => deriv_of_slope (hp i d).2))

private theorem continuous_totalEnergy {n : ℕ} (ω : ℝ) :
    Continuous (totalEnergy (n := n) ω) := by
  unfold totalEnergy energyAt
  fun_prop

/-- Ordinary derivative of the total energy for any differentiable state curve. -/
theorem totalEnergy_curve_derivative {n : ℕ} (ω : ℝ)
    {z : ℝ → State n} {v : State n} {s : ℝ} (hd : HasDerivAt z v s) :
    HasDerivAt (fun r => totalEnergy ω (z r)) (∑ i, energyRate ω (z s) v i) s := by
  have coord (i : Site n) (d : Fin 2) (p : State n →L[ℝ] Field n) :
      HasDerivAt (fun t => p (z t) i d) (p v i d) s := by
    let L := (ContinuousLinearMap.proj d : Plane →L[ℝ] ℝ).comp
      ((ContinuousLinearMap.proj i : Field n →L[ℝ] Plane).comp p)
    exact L.hasFDerivAt.comp_hasDerivAt s hd
  apply HasDerivAt.fun_sum
  intro i _
  have hj (d : Fin 2) :
      HasDerivAt (fun t => ((z t).2 i d)^2 + ((z t).1 i d - (z t).1 (prev i) d)^2
          + ω^2 * ((z t).1 i d)^2)
        (2 * ((z s).2 i d * v.2 i d +
         ((z s).1 i d - (z s).1 (prev i) d) * (v.1 i d - v.1 (prev i) d) +
         ω^2 * (z s).1 i d * v.1 i d)) s := by
    have hp := coord i d (ContinuousLinearMap.snd ℝ (Field n) (Field n))
    have hq := coord i d (ContinuousLinearMap.fst ℝ (Field n) (Field n))
    have hm := coord (prev i) d (ContinuousLinearMap.fst ℝ (Field n) (Field n))
    convert (((hp.pow 2).add ((hq.sub hm).pow 2)).add ((hq.pow 2).const_mul (ω^2))) using 1
    · funext t
      rfl
    · simp
      ring
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun d _ => hj d).div_const 2
  simpa [energyAt, energyRate, ← Finset.mul_sum] using hsum

/-- A continuous scalar observable with zero derivative between the finitely many
clock switches on every bounded interval is constant on the physical half-line. -/
theorem const_between_clock_switches {f : ℝ → ℝ} {σ ε : ℝ} (hσ : 0 ≤ σ) (hε : 0 < ε)
    (hc : ContinuousOn f (Ici 0))
    (hd : ∀ t, 0 < t → (∀ j : ℕ, σ + t/ε ≠ (j : ℝ)) → HasDerivAt f 0 t) :
    ∀ t, 0 ≤ t → f t = f 0 := by
  have step (k : ℕ) : ∀ t : ℝ, 0 ≤ t → σ + t/ε ≤ (k : ℝ) → f t = f 0 := by
    induction k with
    | zero =>
      intro t ht h
      obtain rfl : t = 0 := by
        by_contra hn
        have := div_pos (lt_of_le_of_ne ht (Ne.symm hn)) hε
        simp at h
        linarith
      rfl
    | succ k ih =>
      intro t ht h
      by_cases he : σ + t/ε ≤ (k : ℝ)
      · exact ih _ ht he
      let a := max 0 (ε * ((k : ℝ)-σ))
      have ha : 0 ≤ a := le_max_left _ _
      have hfa : f a = f 0 := by
        by_cases h0 : ε * ((k : ℝ)-σ) ≤ 0
        · simp [a, max_eq_left h0]
        · apply ih _ ha
          rw [show a = ε*((k : ℝ)-σ) from max_eq_right (le_of_not_ge h0)]
          rw [mul_comm ε, mul_div_cancel_right₀ _ hε.ne']
          linarith
      have hle : a ≤ t := by
        apply max_le ht
        rw [mul_comm, ← le_div_iff₀ hε]
        linarith
      rcases eq_or_lt_of_le hle with rfl | hat
      · exact hfa
      have hfc : ContinuousOn f (Icc a t) := hc.mono fun u hu => ha.trans hu.1
      have hfd (u : ℝ) (hu : u ∈ Ioo a t) : HasDerivAt f 0 u := by
        apply hd u (ha.trans_lt hu.1)
        have hlo : (k : ℝ) < σ+u/ε := by
          have hxu := (le_max_right 0 (ε*((k : ℝ)-σ))).trans_lt hu.1
          rw [mul_comm ε, ← lt_div_iff₀ hε] at hxu
          linarith
        have hhi : σ+u/ε < (k+1 : ℕ) := by
          have := (div_lt_div_iff_of_pos_right hε).mpr hu.2
          linarith
        intro j hj
        by_cases hjk : j ≤ k
        · have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
          linarith
        · have hjk' : ((k+1 : ℕ) : ℝ) ≤ j := by exact_mod_cast (by omega : k+1 ≤ j)
          linarith
      obtain ⟨u,hu,hzero⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hat hfc hfd
      have hx := (div_eq_zero_iff.mp hzero.symm).resolve_right (sub_ne_zero.mpr hat.ne')
      exact (sub_eq_zero.mp hx).trans hfa
  intro t ht
  obtain ⟨k,hk⟩ := exists_nat_ge (σ+t/ε)
  exact step k t ht hk

private theorem energy_invariant_of_path {n : ℕ} (ω ε : ℝ) (w : Sample n)
    (hσ : 0 ≤ w.2.2) (hε : 0 < ε) {z : ℝ → State n} (hc : ContinuousOn z (Ici 0))
    (hd : ∀ t, 0 < t → (∀ k : ℕ, w.2.2+t/ε ≠ (k:ℝ)) →
      HasDerivAt z (cellGenerator ω ε w.2.1 ⌊w.2.2+t/ε⌋₊ (z t)) t) :
    ∀ t, 0 ≤ t → totalEnergy ω (z t) = totalEnergy ω (z 0) := by
  apply const_between_clock_switches hσ hε ((continuous_totalEnergy ω).comp_continuousOn hc)
  intro t ht hr
  change HasDerivAt (fun r => totalEnergy ω (z r)) 0 t
  simpa only [cell_energy_rate_sum] using totalEnergy_curve_derivative ω (hd t ht hr)

/-- Conservation throughout the original switched equation, at every physical time. -/
theorem satisfiesCatIVP.totalEnergy_eq {n : ℕ} {ω ε : ℝ} {w : Sample n}
    {z : ℝ → State n} (h : satisfiesCatIVP ω ε w z) (hσ : w.2.2 ∈ unitInterval)
    (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) : totalEnergy ω (z t) = totalEnergy ω w.1 := by
  simpa [h.1] using energy_invariant_of_path ω ε w hσ.1 hε h.2.1
    (fun _ => h.hasDerivAt) t ht

private theorem zero_of_zero_totalEnergy {n : ℕ} {ω : ℝ} (hω : 0 < ω)
    (z : State n) (hz : totalEnergy ω z = 0) : z = 0 := by
  have hlocal (i : Site n) : energyAt ω z i = 0 := by
    apply (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := energyAt ω z) ?_).mp hz i
    · exact Finset.mem_univ i
    · intro j _
      unfold energyAt
      positivity
  have hcoord (i : Site n) (d : Fin 2) : z.1 i d = 0 ∧ z.2 i d = 0 := by
    have hi := hlocal i
    unfold energyAt at hi
    have hsum := (div_eq_zero_iff.mp hi).resolve_right (by norm_num)
    have term := (Finset.sum_eq_zero_iff_of_nonneg (f := fun j : Fin 2 =>
      (z.2 i j)^2 + (z.1 i j - z.1 (prev i) j)^2 + ω^2*(z.1 i j)^2)
      (fun _ _ => by positivity)).mp hsum d (Finset.mem_univ _)
    have hq : 0 ≤ ω^2 * (z.1 i d)^2 := by positivity
    have hpin : ω^2 * (z.1 i d)^2 = 0 := by
      nlinarith [sq_nonneg (z.2 i d), sq_nonneg (z.1 i d - z.1 (prev i) d)]
    have hqzero := (mul_eq_zero.mp hpin).resolve_left (pow_ne_zero _ hω.ne')
    exact ⟨by nlinarith, by nlinarith [sq_nonneg (z.1 i d - z.1 (prev i) d)]⟩
  exact Prod.ext (funext fun i => funext fun d => (hcoord i d).1)
    (funext fun i => funext fun d => (hcoord i d).2)

/-- Uniqueness on the physical half-line. The IVP leaves negative times unspecified. -/
theorem satisfiesCatIVP_unique {n : ℕ} {ω ε : ℝ} (hω : 0 < ω) (hε : 0 < ε)
    {w : Sample n} (hσ : w.2.2 ∈ unitInterval) {z v : ℝ → State n}
    (hz : satisfiesCatIVP ω ε w z) (hv : satisfiesCatIVP ω ε w v) :
    EqOn z v (Ici 0) := by
  intro t ht
  let d := fun s => z s - v s
  have hdz : d 0 = 0 := by simp [d, hz.1, hv.1]
  have hc : ContinuousOn d (Ici 0) := hz.2.1.sub hv.2.1
  have hd (s : ℝ) (hs : 0 < s) (hr : ∀ k : ℕ, w.2.2+s/ε ≠ (k:ℝ)) :
      HasDerivAt d (cellGenerator ω ε w.2.1 ⌊w.2.2+s/ε⌋₊ (d s)) s := by
    let A := cellGeneratorCLM ω ε w.2.1 ⌊w.2.2+s/ε⌋₊
    change HasDerivAt d (A (z s-v s)) s
    rw [map_sub]
    exact (hz.hasDerivAt hs hr).sub (hv.hasDerivAt hs hr)
  have henergy := energy_invariant_of_path ω ε w hσ.1 hε hc hd t ht
  rw [hdz] at henergy
  have hezero : totalEnergy ω (0 : State n) = 0 := by simp [totalEnergy, energyAt]
  exact sub_eq_zero.mp (zero_of_zero_totalEnergy hω (d t) (henergy.trans hezero))

end H2Path.Model
