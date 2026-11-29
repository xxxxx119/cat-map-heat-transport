import H2Analysis.Response
import OscModes

noncomputable section
open Filter H2Path
open scoped Topology
namespace H2Path.Model.ResearchQuestion

/-- A bounded array with vanishing local residual for the pinned difference
operator tends to zero at each fixed offset. The bound is uniform in the offset,
while each eventual statement may depend on the offset. -/
theorem mean_pinned_stability {ι : Type*} {l : Filter ι} {a C : ℝ}
    (ha : 2 < a) (Y : ℤ → ι → ℝ)
    (bounded : ∀ d, ∀ᶠ v in l, |Y d v| ≤ C)
    (res : ∀ d, Tendsto (fun v => a*Y d v-Y (d+1) v-Y (d-1) v) l (𝓝 0))
    (d : ℤ) : Tendsto (Y d) l (𝓝 0) := by
  have ha0 : 0 < a := by linarith
  let q := 2/a
  have hq : 0 ≤ q := (div_pos (by norm_num) ha0).le
  have hq1 : q < 1 := (div_lt_one ha0).mpr ha
  have step (k : ℕ) : ∀ (j : ℤ) (e : ℝ), 0 < e → ∀ᶠ v in l, |Y j v| ≤ q^k*C+e := by
    induction k with
    | zero =>
      intro j e he
      filter_upwards [bounded j] with v hv
      simpa only [pow_zero,one_mul] using hv.trans (le_add_of_nonneg_right he.le)
    | succ k ih =>
      intro j e he
      have herr := Metric.tendsto_nhds.mp (res j) (a*e/2) (by positivity)
      filter_upwards [ih (j+1) (a*e/4) (by positivity),ih (j-1) (a*e/4) (by positivity),
        herr] with v hp hm hr
      rw [Real.dist_eq,sub_zero] at hr
      have eq : a*Y j v = (a*Y j v-Y (j+1) v-Y (j-1) v)+Y (j+1) v+Y (j-1) v := by ring
      have h : |(a*Y j v-Y (j+1) v-Y (j-1) v)+Y (j+1) v+Y (j-1) v| ≤
          |a*Y j v-Y (j+1) v-Y (j-1) v| + |Y (j+1) v| + |Y (j-1) v| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      rw [← eq,abs_mul,abs_of_pos ha0] at h
      have hq' : a*q = 2 := by dsimp [q]; field_simp
      apply le_of_mul_le_mul_left (a := a) _ ha0
      rw [pow_succ]
      calc
        a*|Y j v| ≤ (a*e/2+(q^k*C+a*e/4))+(q^k*C+a*e/4) :=
          h.trans (add_le_add (add_le_add hr.le hp) hm)
        _ = a*(q^k*q*C+e) := by linear_combination -(q^k*C)*hq'
  apply Metric.tendsto_nhds.mpr
  intro e he
  have hc := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const C
  rw [zero_mul] at hc
  obtain ⟨k,hk⟩ := (hc.eventually_lt_const (show 0 < e/2 by positivity)).exists
  filter_upwards [step k d (e/2) (by positivity)] with v hv
  rw [Real.dist_eq,sub_zero]
  linarith

/-- Green inversion for weighted integrated QQ/PP arrays. No convergence
assumption on the zero-offset momentum correlation is needed. -/
theorem mean_green_inversion {ι : Type*} {l : Filter ι} {ω C C' : ℝ} (hω : 0 < ω)
    (Q P : ℤ → ι → ℝ) (bQ : ∀ d, ∀ᶠ v in l, |Q d v| ≤ C)
    (bP : ∀ᶠ v in l, |P 0 v| ≤ C')
    (rec : ∀ d, Tendsto (fun v => (ω^2+2)*Q d v-Q (d+1) v-Q (d-1) v-P d v) l (𝓝 0))
    (off : ∀ d : ℤ, d ≠ 0 → Tendsto (P d) l (𝓝 0)) (d : ℤ) :
    Tendsto (fun v => Q d v-pinGreen ω d*P 0 v) l (𝓝 0) := by
  have hd : 0 < pinDisc ω := by unfold pinDisc; positivity
  let Y := fun d v => Q d v-pinGreen ω d*P 0 v
  apply mean_pinned_stability (a := ω^2+2) (C := C + (1/pinDisc ω)*C') (by nlinarith [sq_pos_of_pos hω]) Y _ _ d
  · intro j
    have hG : |pinGreen ω j| ≤ 1/pinDisc ω := by
      unfold pinGreen
      rw [abs_div,abs_of_pos hd,abs_of_nonneg (pow_nonneg (greenRatio_interval hω).1.le _)]
      exact div_le_div_of_nonneg_right (pow_le_one₀ (greenRatio_interval hω).1.le (greenRatio_interval hω).2.le) hd.le
    filter_upwards [bQ j,bP] with v hv hp
    refine (abs_sub _ _).trans (add_le_add hv ?_)
    rw [abs_mul]
    exact mul_le_mul hG hp (abs_nonneg _) (by positivity)
  · intro j
    let D := if j=0 then (1:ℝ) else 0
    have hs : Tendsto (fun v => P j v-D*P 0 v) l (𝓝 0) := by
      by_cases hj : j = 0
      · simpa [hj,D] using (tendsto_const_nhds : Tendsto (fun _ : ι => (0:ℝ)) l (𝓝 0))
      · simpa [D,hj] using off j hj
    have eq : (fun v => (ω^2+2)*Y j v-Y (j+1) v-Y (j-1) v) =
        (fun v => ((ω^2+2)*Q j v-Q (j+1) v-Q (j-1) v-P j v)+(P j v-D*P 0 v)) := by
      funext v
      dsimp [Y]
      linear_combination -(P 0 v) * green_lattice_equation hω j
    rw [eq]
    simpa using (rec j).add hs

theorem mean_green_energy_coefficient {ω : ℝ} (hω : 0 < ω) :
    (1+(ω^2+2)*pinGreen ω 0-2*pinGreen ω 1)/2 = 1 := by
  have h := green_lattice_equation hω 0
  norm_num at h
  have hs : pinGreen ω (-1) = pinGreen ω 1 := rfl
  rw [hs] at h
  linarith

theorem mean_green_current_coefficient {ω : ℝ} (hω : 0 < ω) :
    1-ω^2*pinGreen ω 0+2*pinGreen ω 1-pinGreen ω 0-pinGreen ω 2 = diffusion ω := by
  have h := green_lattice_equation hω 1
  norm_num at h
  have hg := green_transport_coefficient hω
  unfold diffusion
  rw [add_comm (2:ℝ) (ω^2),← hg]
  linarith

def meanGreenExpression (ω p q₀ q₁ q₂ : ℝ) : ℝ :=
  (p-ω^2*q₀+2*q₁-q₀-q₂) - diffusion ω*((p+(ω^2+2)*q₀-2*q₁)/2)

/-- Substitution of the three local Green entries into the current-minus-energy
observable. The surviving scalar multiplies P₀ and vanishes identically. -/
theorem mean_green_observable_tendsto {ι : Type*} {l : Filter ι} {ω : ℝ} (hω : 0 < ω)
    (Q : ℤ → ι → ℝ) (p R : ι → ℝ)
    (hQ : ∀ d, Tendsto (fun v => Q d v-pinGreen ω d*p v) l (𝓝 0))
    (near : Tendsto (fun v => R v - meanGreenExpression ω (p v) (Q 0 v) (Q 1 v) (Q 2 v))
      l (𝓝 0)) : Tendsto R l (𝓝 0) := by
  let c₀ := -ω^2-1-diffusion ω*(ω^2+2)/2
  let c₁ := 2+diffusion ω
  have eq : R = fun v =>
      (R v-meanGreenExpression ω (p v) (Q 0 v) (Q 1 v) (Q 2 v)) +
      c₀*(Q 0 v-pinGreen ω 0*p v)+c₁*(Q 1 v-pinGreen ω 1*p v)-
      (Q 2 v-pinGreen ω 2*p v) := by
    funext v
    dsimp [meanGreenExpression,c₀,c₁]
    linear_combination (p v)*mean_green_current_coefficient hω -
      (diffusion ω*p v)*mean_green_energy_coefficient hω
  rw [eq]
  simpa using (((near.add ((hQ 0).const_mul c₀)).add ((hQ 1).const_mul c₁)).sub (hQ 2))

end H2Path.Model.ResearchQuestion
