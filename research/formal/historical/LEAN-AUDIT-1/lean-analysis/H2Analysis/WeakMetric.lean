import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace H2Path

/-- For arbitrary clipped test errors, the contribution after k terms is at most
the full geometric tail. No dimension, test independence or fixed-time estimate enters. -/
theorem test_tail_le (a : ℕ → ℝ) (h0 : ∀ j, 0 ≤ a j) (h1 : ∀ j, a j ≤ 1) (k : ℕ) :
    (∑' j : ℕ, (1/2 : ℝ)^(j+k+1) * a (j+k)) ≤ (1/2 : ℝ)^k := by
  let c : ℝ := (1/2 : ℝ)^(k+1)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hge := summable_geometric_two.mul_right c
  have hbound (j : ℕ) : (1/2 : ℝ)^(j+k+1) * a (j+k) ≤ (1/2 : ℝ)^j * c := by
    rw [Nat.add_assoc, pow_add]
    exact mul_le_of_le_one_right (by positivity) (h1 _)
  have hs := Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (h0 (j+k)))
    hbound hge
  calc
    _ ≤ ∑' j : ℕ, (1/2 : ℝ)^j * c := hs.tsum_le_tsum hbound hge
    _ = 2 * c := (hasSum_geometric_two.mul_right c).tsum_eq
    _ = _ := by dsimp [c]; rw [pow_succ]; ring

/-- Exceeding η + 2^(-k) anywhere forces one of the first k test errors to exceed η
at a time on the same path. The time index need not be finite or countable. -/
theorem finite_test_path_event {I : Type*} (e : ℕ → I → ℝ)
    (k : ℕ) (η : ℝ) (hη : 0 ≤ η)
    (hbad : ∃ t, η + (1/2 : ℝ)^k <
      ∑' j : ℕ, (1/2 : ℝ)^(j+1) * min 1 |e j t|) :
    ∃ j < k, ∃ t, η < |e j t| := by
  classical
  obtain ⟨t, ht⟩ := hbad
  by_contra! hgood
  let g := fun j : ℕ => (1/2 : ℝ)^(j+1) * min 1 |e j t|
  have hw := summable_geometric_two.mul_right (1/2 : ℝ)
  have hsmall (j : ℕ) : g j ≤ (1/2 : ℝ)^j * (1/2) := by
    dsimp [g]
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)
  have hg : Summable g := Summable.of_nonneg_of_le
    (fun j => mul_nonneg (by positivity) (le_min (by norm_num) (abs_nonneg _))) hsmall hw
  have hfront : ∑ j ∈ Finset.range k, g j ≤ η := by
    calc
      _ ≤ ∑ j ∈ Finset.range k, (1/2 : ℝ)^j * (η/2) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have htest := (min_le_right 1 |e j t|).trans (hgood j (Finset.mem_range.mp hj) t)
        dsimp [g]
        calc
          _ ≤ (1/2 : ℝ)^(j+1) * η := mul_le_mul_of_nonneg_left htest (by positivity)
          _ = _ := by rw [pow_succ]; ring
      _ = (∑ j ∈ Finset.range k, (1/2 : ℝ)^j) * (η/2) := by rw [Finset.sum_mul]
      _ ≤ 2*(η/2) := mul_le_mul_of_nonneg_right (sum_geometric_two_le k) (by positivity)
      _ = η := by ring
  have htail := test_tail_le (fun j => min 1 |e j t|)
    (fun j => le_min (by norm_num) (abs_nonneg _)) (fun j => min_le_left _ _) k
  have htotal := (hg.sum_add_tsum_nat_add k).symm
  change η + (1/2 : ℝ)^k < ∑' j, g j at ht
  rw [htotal] at ht
  exact (not_lt_of_ge (add_le_add hfront htail)) ht

end H2Path

