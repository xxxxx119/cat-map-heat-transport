import OscModes
import Mathlib.Data.ZMod.Basic

noncomputable section
open Filter
namespace H2Path.Model.ResearchQuestion

/-- Translate the ring by d lattice sites, retaining its original Fin (n+3) indexing. -/
def meanShift (n : ℕ) (d : ℤ) : Equiv.Perm (Site n) :=
  Equiv.addRight (d : ZMod (n+3))

private theorem mean_next_cast {n} (i : Site n) : next i = (i : ZMod (n+3)) + 1 := rfl

@[simp] theorem meanShift_zero (n : ℕ) : meanShift n 0 = Equiv.refl _ := by
  apply Equiv.ext
  intro (i : ZMod (n+3))
  change i + (↑(0:ℤ) : ZMod (n+3)) = i
  simp

theorem meanShift_succ {n} (d : ℤ) (i : Site n) :
    meanShift n (d+1) i = next (meanShift n d i) := by
  change ZMod (n+3) at i
  change i + ((d+1 : ℤ) : ZMod (n+3)) = (i+(d:ZMod (n+3)))+1
  push_cast
  abel

theorem meanShift_pred {n} (d : ℤ) (i : Site n) :
    meanShift n (d-1) i = prev (meanShift n d i) := by
  have h := meanShift_succ (d-1) i
  rw [sub_add_cancel] at h
  rw [h,prev_next]

theorem meanShift_commutes {n} (d : ℤ) (i : Site n) :
    meanShift n d (next i) = next (meanShift n d i) := by
  change ZMod (n+3) at i
  change i + 1 + (d:ZMod (n+3)) = (i+(d:ZMod (n+3)))+1
  abel

theorem meanShift_ne_eventually (d : ℤ) (hd : d ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Site n, meanShift n d i ≠ i := by
  filter_upwards [eventually_ge_atTop d.natAbs] with n hn i
  intro h
  change ZMod (n+3) at i
  change i + (d : ZMod (n+3)) = i at h
  have hz : (d : ZMod (n+3)) = 0 := add_left_cancel (a:=i) (h.trans (add_zero i).symm)
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd d (n+3)).mp hz
  have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr hd) (Int.natAbs_dvd_natAbs.mpr hdvd)
  simp at hh
  omega

end H2Path.Model.ResearchQuestion
