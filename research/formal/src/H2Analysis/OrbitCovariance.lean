import H2Analysis.Marginal
import H2Analysis.ClockAngle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators

namespace H2Path.Model

/-- Fourier frequency of the original sine observable after k cat iterations. -/
def orbitFreq : ℕ → ℤ × ℤ
  | 0 => (1, 2)
  | k+1 => let p := orbitFreq k; (2*p.1+p.2, p.1+p.2)

def orbitAngle (p : ℤ × ℤ) (y : Plane) :=
  (p.2 : ℝ) * (2 * Real.pi) * y 1 + (p.1 : ℝ) * (2 * Real.pi) * y 0

private theorem orbitFreq_pos (k : ℕ) : 0 < (orbitFreq k).1 ∧ 0 < (orbitFreq k).2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    dsimp only [orbitFreq]
    constructor <;> omega

theorem orbitFreq_strict : StrictMono (fun k => (orbitFreq k).2) :=
  strictMono_nat_of_lt_succ (fun k => by
    dsimp [orbitFreq]
    linarith [(orbitFreq_pos k).1])

/-- Exact character under iteration, including the integer representative shifts. -/
theorem observable_iterate_frequency (k : ℕ) (y : Plane) :
    observable ((catMap^[k]) y) = Real.sin (orbitAngle (orbitFreq k) y) := by
  induction k generalizing y with
  | zero =>
    change Real.sin _ = Real.sin _
    congr 1
    simp [orbitAngle, orbitFreq]
    ring
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    let p := orbitFreq k
    let m : ℤ := p.1*⌊2*y 0 + y 1⌋ + p.2*⌊y 0 + y 1⌋
    rw [← Real.sin_sub_int_mul_two_pi (orbitAngle (orbitFreq (k+1)) y) m]
    congr 1
    simp [orbitAngle, orbitFreq, catMap, Int.fract, m, p, -Int.self_sub_floor]
    ring

private theorem one_coordinate_integral (f : ℝ → ℝ) (b : ℤ) (hb : b ≠ 0) (d : ℝ)
    (hf : (∫ x in d..d + b * (2 * Real.pi), f x) = 0) :
    (∫ u, f ((b:ℝ)*(2*Real.pi)*u + d) ∂coordinateHaar) = 0 := by
  have hc : (b:ℝ)*(2*Real.pi) ≠ 0 := mul_ne_zero (by exact_mod_cast hb) (by positivity)
  rw [coordinateHaar, unitInterval, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_mul_add f hc]
  simp [add_comm, hf]

private theorem haar_character (f : ℝ → ℝ) (p : ℤ × ℤ) (hc : Continuous f)
    (hb : ∀ x, |f x| ≤ 1)
    (hzero : ∀ d : ℝ, (∫ u, f ((p.2 : ℝ)*(2*Real.pi)*u + d) ∂coordinateHaar) = 0) :
    (∫ y : Plane, f (orbitAngle p y) ∂Measure.pi (fun _ : Fin 2 => coordinateHaar)) = 0 := by
  let g (v : ℝ × ℝ) := f ((p.2 : ℝ)*(2*Real.pi)*v.2 + (p.1 : ℝ)*(2*Real.pi)*v.1)
  have hg : Continuous g := by unfold g; fun_prop
  have hi : Integrable g (coordinateHaar.prod coordinateHaar) :=
    Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ (fun v => hb _))
  calc
    _ = ∫ v, g v ∂coordinateHaar.prod coordinateHaar :=
      (measurePreserving_finTwoArrow coordinateHaar).integral_comp' g
    _ = ∫ x, (∫ u, g (x,u) ∂coordinateHaar) ∂coordinateHaar := integral_prod g hi
    _ = 0 := by simp [g, hzero]

private theorem haar_cosine (p : ℤ × ℤ) (hp : p.2 ≠ 0) :
    (∫ y : Plane, Real.cos (orbitAngle p y) ∂Measure.pi (fun _ : Fin 2 => coordinateHaar)) = 0 := by
  apply haar_character Real.cos p Real.continuous_cos Real.abs_cos_le_one
  intro d
  apply one_coordinate_integral _ _ hp
  simp [Real.sin_add_int_mul_two_pi]

/-- Exact vanishing of every original one-site orbit mean under normalized Haar. -/
theorem haar_orbit_mean (k : ℕ) :
    (∫ y : Plane, observable ((catMap^[k]) y) ∂Measure.pi (fun _ : Fin 2 => coordinateHaar)) = 0 := by
  simp_rw [observable_iterate_frequency]
  apply haar_character Real.sin _ Real.continuous_sin Real.abs_sin_le_one
  intro d
  apply one_coordinate_integral _ _ (orbitFreq_pos k).2.ne'
  simp [Real.cos_add_int_mul_two_pi]

private theorem integrable_cosine (p : ℤ × ℤ) :
    Integrable (fun y : Plane => Real.cos (orbitAngle p y)) (Measure.pi fun _ : Fin 2 => coordinateHaar) := by
  apply Integrable.of_bound (C := 1)
  · exact (show Continuous (fun y : Plane => Real.cos (orbitAngle p y)) by unfold orbitAngle; fun_prop).aestronglyMeasurable
  · exact ae_of_all _ (fun y => Real.abs_cos_le_one _)

/-- Pair covariance of the very same Haar orbit. The mean at each time is zero,
and all distinct iterates have distinct positive second Fourier frequencies. -/
theorem haar_orbit_product (k l : ℕ) :
    (∫ y : Plane, observable ((catMap^[k]) y) * observable ((catMap^[l]) y)
      ∂Measure.pi (fun _ : Fin 2 => coordinateHaar)) = if k = l then 1/2 else 0 := by
  let p := orbitFreq k
  let q := orbitFreq l
  let a : ℤ × ℤ := (p.1-q.1, p.2-q.2)
  let b : ℤ × ℤ := (p.1+q.1, p.2+q.2)
  have ht (y : Plane) : observable ((catMap^[k]) y) * observable ((catMap^[l]) y) =
      (Real.cos (orbitAngle a y) - Real.cos (orbitAngle b y))/2 := by
    simp only [observable_iterate_frequency]
    have hm : orbitAngle a y = orbitAngle p y - orbitAngle q y := by simp [a, orbitAngle]; ring
    have hp : orbitAngle b y = orbitAngle p y + orbitAngle q y := by simp [b, orbitAngle]; ring
    rw [hm, hp, ← Real.two_mul_sin_mul_sin]
    dsimp [p,q]
    ring
  simp_rw [ht]
  rw [integral_div, integral_sub (integrable_cosine a) (integrable_cosine b), haar_cosine b (by
    change (orbitFreq k).2 + (orbitFreq l).2 ≠ 0
    linarith [(orbitFreq_pos k).2, (orbitFreq_pos l).2])]
  split_ifs with h
  · subst l
    simp [a,p,q,orbitAngle]
  · rw [haar_cosine a (sub_ne_zero.mpr (fun heq => h (orbitFreq_strict.injective heq)))]
    norm_num

private theorem continuous_orbit_value (k : ℕ) :
    Continuous (fun y : Plane => observable ((catMap^[k]) y)) := by
  simp_rw [observable_iterate_frequency]
  unfold orbitAngle
  fun_prop

/-- A weighted deterministic sum of the orbit increments has exactly the Brownian
second moment with single-step variance one half. -/
theorem haar_weighted_orbit_second_moment (s : Finset ℕ) (c : ℕ → ℝ) :
    (∫ y : Plane, (∑ k ∈ s, c k * observable ((catMap^[k]) y))^2
      ∂Measure.pi (fun _ : Fin 2 => coordinateHaar)) = ∑ k ∈ s, (c k)^2 / 2 := by
  classical
  let μ := Measure.pi (fun _ : Fin 2 => coordinateHaar)
  let O (k : ℕ) (y : Plane) := observable ((catMap^[k]) y)
  let P (k l : ℕ) (y : Plane) := c k*c l*(O k y*O l y)
  have hi (k l : ℕ) : Integrable (P k l) μ := by
    apply Integrable.const_mul
    apply Integrable.of_bound (C := 1)
    · exact ((continuous_orbit_value k).mul (continuous_orbit_value l)).aestronglyMeasurable
    · refine ae_of_all _ (fun y => ?_)
      change |O k y * O l y| ≤ 1
      rw [abs_mul]
      calc
        _ ≤ 1 * |O l y| := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
        _ = |O l y| := one_mul _
        _ ≤ 1 := Real.abs_sin_le_one _
  have he (y : Plane) : (∑ k ∈ s, c k * O k y)^2 = ∑ k ∈ s, ∑ l ∈ s, P k l y := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    dsimp [P]
    ring
  change (∫ y, (∑ k ∈ s, c k * O k y)^2 ∂μ) = _
  simp_rw [he]
  rw [integral_finsetSum s (fun k _ => integrable_finsetSum _ (fun l _ => hi k l))]
  apply Finset.sum_congr rfl
  intro k hk
  rw [integral_finsetSum s (fun l _ => hi k l), Finset.sum_eq_single_of_mem k hk]
  · simp [P, O, μ, integral_const_mul, haar_orbit_product]
    ring
  · intro l hl hlk
    simp [P, O, μ, integral_const_mul, haar_orbit_product, Ne.symm hlk]

private theorem original_site_integral {ω : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (h : legalInitial ω laws ρ) {n : ℕ} (i : Site n) (f : Plane → ℝ) (hf : Continuous f) :
    (∫ w, f (w.2.1 i) ∂(laws n : Measure (Sample n))) =
      ∫ y, f y ∂Measure.pi (fun _ : Fin 2 => coordinateHaar) := by
  let ν := Measure.pi (fun _ : Fin 2 => coordinateHaar)
  have hfield : MeasurePreserving (fun w : Sample n => w.2.1) (laws n : Measure (Sample n)) (fieldHaar n) :=
    ⟨measurable_snd.fst, legalInitial_fast_marginal h n⟩
  have hsite := (measurePreserving_eval (fun _ : Site n => ν) i).comp hfield
  change _ = ∫ y, f y ∂ν
  rw [← hsite.map_eq, integral_map hsite.measurable.aemeasurable hf.aestronglyMeasurable]
  rfl

/-- Under any original admissible law the selected site's mean and every pair
covariance coincide with the Haar identities, regardless of the common clock. -/
theorem legalInitial_site_orbit_moments {ω : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (h : legalInitial ω laws ρ) {n : ℕ} (i : Site n) (k l : ℕ) :
    ((∫ w, observable ((catMap^[k]) (w.2.1 i)) ∂(laws n : Measure (Sample n))) = 0) ∧
    (∫ w, observable ((catMap^[k]) (w.2.1 i)) * observable ((catMap^[l]) (w.2.1 i))
      ∂(laws n : Measure (Sample n))) = if k = l then 1/2 else 0 := by
  constructor
  · exact (original_site_integral h i _ (continuous_orbit_value k)).trans (haar_orbit_mean k)
  · exact (original_site_integral h i _ ((continuous_orbit_value k).mul (continuous_orbit_value l))).trans
      (haar_orbit_product k l)

/-- The exact finite-block second moment on a site of the original law. -/
theorem legalInitial_weighted_site_second_moment {ω : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (h : legalInitial ω laws ρ) {n : ℕ} (i : Site n) (s : Finset ℕ) (c : ℕ → ℝ) :
    (∫ w, (∑ k ∈ s, c k * observable ((catMap^[k]) (w.2.1 i)))^2
      ∂(laws n : Measure (Sample n))) = ∑ k ∈ s, (c k)^2 / 2 := by
  apply Eq.trans (b := ∫ y : Plane, (∑ k ∈ s, c k * observable ((catMap^[k]) y))^2
    ∂Measure.pi (fun _ : Fin 2 => coordinateHaar))
  · exact original_site_integral h i _ ((continuous_finsetSum s
      (fun k _ => continuous_const.mul (continuous_orbit_value k))).pow 2)
  · exact haar_weighted_orbit_second_moment s c

/-- At an unshifted physical mesh endpoint the integrated quarter-turn coefficient
is exactly the normalized finite orbit sum. -/
theorem clockAngle_unshifted_mesh (y : Plane) {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    clockAngle y ε 0 (ε*K) = ∑ k ∈ Finset.range K, Real.sqrt ε * observable ((catMap^[k]) y) := by
  have he (k : ℕ) : EqOn (orbitSignal y) (fun _ => observable ((catMap^[k]) y))
      (uIoo (k : ℝ) ((k+1 : ℕ) : ℝ)) := by
    rw [uIoo_of_le (by exact_mod_cast Nat.le_succ k)]
    intro u hu
    have hfloor := Nat.floor_eq_on_Ico k u ⟨hu.1.le, by simpa using hu.2⟩
    simp [orbitSignal,hfloor]
  have hi (k : ℕ) : IntervalIntegrable (orbitSignal y) volume k ((k+1 : ℕ) : ℝ) :=
    (intervalIntegrable_congr_uIoo (he k)).mpr intervalIntegrable_const
  have hc (k : ℕ) : (∫ u in (k : ℝ)..((k+1 : ℕ):ℝ), orbitSignal y u) =
      observable ((catMap^[k]) y) := by
    rw [intervalIntegral.integral_congr_uIoo (he k)]
    simp
  rw [clockAngle_scaled y hε, zero_add, mul_div_cancel_left₀ _ hε.ne', ← Finset.mul_sum]
  congr 1
  have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k:ℝ))
    (n := K) (fun k _ => hi k)
  simpa only [Nat.cast_zero, hc] using h.symm

/-- The exact second moment of the physical unshifted driver under the full original
law at mesh time K ε. The shift estimate for dependent clocks is pathwise. -/
theorem legalInitial_clockAngle_mesh_second_moment {ω : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (h : legalInitial ω laws ρ) {n : ℕ} (i : Site n) {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    (∫ w, (clockAngle (w.2.1 i) ε 0 (ε*K))^2 ∂(laws n : Measure (Sample n))) = (K:ℝ)*ε/2 := by
  simp_rw [clockAngle_unshifted_mesh _ hε]
  rw [legalInitial_weighted_site_second_moment h i (Finset.range K) (fun _ => Real.sqrt ε)]
  simp [Real.sq_sqrt hε.le]
  ring

end H2Path.Model
