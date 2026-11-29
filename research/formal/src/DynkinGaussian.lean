import BridgeQuestionB
import DynkinIntegrable
import Mathlib.Probability.Independence.Integration

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators

namespace H2Path.Model.ResearchQuestion

/-- Character of the actual centred Gaussian increment, including zero variance. -/
theorem gaussian_rotation_character (v : ℝ≥0) (t : ℝ) :
    (∫ x : ℝ, Real.cos (t*x) ∂gaussianReal 0 v) = Real.exp (-(v:ℝ)*t^2/2) ∧
    (∫ x : ℝ, Real.sin (t*x) ∂gaussianReal 0 v) = 0 := by
  let f := fun x : ℝ => Complex.exp (((t*x:ℝ):ℂ) * Complex.I)
  have hf : Integrable f (gaussianReal 0 v) := by
    apply Integrable.of_bound (C := 1) (by dsimp [f]; fun_prop)
    exact ae_of_all _ fun x => by simp [f, Complex.norm_exp]
  have hit : (∫ x : ℝ, f x ∂gaussianReal 0 v) = ((Real.exp (-(v:ℝ)*t^2/2):ℝ):ℂ) := by
    have h := charFun_gaussianReal (μ := 0) (v := v) t
    rw [charFun_apply_real] at h
    simpa [f, Complex.ofReal_exp, neg_mul, neg_div] using h
  constructor
  · have h := integral_re hf
    rw [hit] at h
    simp only [RCLike.re_eq_complex_re, Complex.ofReal_re] at h
    simpa [f, RCLike.re_eq_complex_re, Complex.exp_re] using h
  · have h := integral_im hf
    rw [hit] at h
    simp only [RCLike.im_eq_complex_im, Complex.ofReal_im] at h
    simpa [f, RCLike.im_eq_complex_im, Complex.exp_im] using h

def angleCoeff (b : Bool) (x : ℝ) : ℝ :=
  if b then Real.sin x else Real.cos x - 1

private lemma coeff_cont (b : Bool) : Continuous (angleCoeff b) := by
  cases b <;> unfold angleCoeff <;> simp <;> fun_prop

private lemma coeff_bound (b : Bool) (x : ℝ) : |angleCoeff b x| ≤ 2 := by
  cases b <;> simp [angleCoeff]
  · exact abs_le.mpr ⟨by linarith [Real.neg_one_le_cos x], by linarith [Real.cos_le_one x]⟩
  · linarith [Real.abs_sin_le_one x]

private lemma int_cos (t : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (fun x : ℝ => Real.cos (t*x)) μ :=
  Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => Real.abs_cos_le_one _)

private lemma int_sin (t : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (fun x : ℝ => Real.sin (t*x)) μ :=
  Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => Real.abs_sin_le_one _)

/-- Exact single-coordinate expectations under the increment law of variance h/2. -/
theorem gaussian_angle_coeff (h : ℝ≥0) (b : Bool) :
    (∫ x : ℝ, angleCoeff b x ∂gaussianReal 0 (h/2)) =
      if b then 0 else Real.exp (-(h:ℝ)/4) - 1 := by
  have hc := (gaussian_rotation_character (h/2) 1).1
  have hs := (gaussian_rotation_character (h/2) 1).2
  have hi : Integrable Real.cos (gaussianReal 0 (h/2)) := by simpa using int_cos 1 _
  have hc1 : (∫ x : ℝ, Real.cos x ∂gaussianReal 0 (h/2)) = Real.exp (-(h:ℝ)/4) := by
    simp only [one_mul,one_pow,mul_one] at hc
    convert hc using 2 <;> push_cast <;> ring
  cases b
  · simp only [angleCoeff, Bool.false_eq_true, ite_false]
    rw [integral_sub hi (integrable_const _)]
    rw [hc1,integral_const]; simp
  · simpa [angleCoeff] using hs

/-- Exact second moments of the two coefficients of a site increment. -/
theorem gaussian_angle_coeff_pair (h : ℝ≥0) (b d : Bool) :
    (∫ x : ℝ, angleCoeff b x * angleCoeff d x ∂gaussianReal 0 (h/2)) =
      if b then (if d then (1 - Real.exp (-(h:ℝ)))/2 else 0)
      else (if d then 0 else (1 + Real.exp (-(h:ℝ)))/2 - 2*Real.exp (-(h:ℝ)/4) + 1) := by
  let μ := gaussianReal 0 (h/2)
  have h1 := gaussian_rotation_character (h/2) 1
  have h2 := gaussian_rotation_character (h/2) 2
  have hc2 : (∫ x : ℝ, Real.cos (2*x) ∂μ) = Real.exp (-(h:ℝ)) := by
    convert h2.1 using 2 <;> push_cast <;> ring
  have hs2 := h2.2
  have hc1 : (∫ x : ℝ, Real.cos x ∂μ) = Real.exp (-(h:ℝ)/4) := by
    simp only [one_mul,one_pow,mul_one] at h1
    convert h1.1 using 2 <;> push_cast <;> ring
  have hs1 : (∫ x : ℝ, Real.sin x ∂μ) = 0 := by simpa [μ] using h1.2
  have hic : Integrable Real.cos μ := by simpa using int_cos 1 μ
  have his : Integrable Real.sin μ := by simpa using int_sin 1 μ
  have cross : (∫ x : ℝ, (Real.cos x - 1) * Real.sin x ∂μ) = 0 := by
    have H (x : ℝ) : (Real.cos x - 1)*Real.sin x = Real.sin (2*x)/2 - Real.sin x := by
      rw [Real.sin_two_mul]; ring
    simp_rw [H]
    rw [integral_sub ((int_sin 2 μ).div_const _) his, integral_div, hs1, hs2]
    ring
  cases b <;> cases d <;> simp only [angleCoeff, Bool.false_eq_true, ite_false, ite_true]
  · change (∫ x : ℝ, (Real.cos x - 1) * (Real.cos x-1) ∂μ) = _
    have H (x : ℝ) : (Real.cos x - 1) * (Real.cos x - 1) =
        (1 + Real.cos (2*x))/2 - 2*Real.cos x + 1 := by rw [Real.cos_two_mul]; ring
    simp_rw [H]
    have ip : Integrable (fun x : ℝ => (1+Real.cos (2*x))/2) μ :=
      ((integrable_const (1:ℝ)).add (int_cos 2 μ)).div_const 2
    have iq : Integrable (fun x : ℝ => 2*Real.cos x) μ := hic.const_mul 2
    have isub : Integrable (fun x : ℝ => (1+Real.cos (2*x))/2-2*Real.cos x) μ := ip.sub iq
    rw [integral_add isub (integrable_const (1:ℝ)),
        integral_sub ip iq, integral_div,
        integral_add (integrable_const _) (int_cos 2 μ), integral_const_mul, hc1,hc2]
    simp
  · exact cross
  · simpa [mul_comm] using cross
  · change (∫ x : ℝ, Real.sin x * Real.sin x ∂μ) = _
    have H (x : ℝ) : Real.sin x * Real.sin x = (1 - Real.cos (2*x))/2 := by
      rw [Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq x]
    simp_rw [H]
    rw [integral_div,integral_sub (integrable_const _) (int_cos 2 μ), hc2]
    simp

abbrev angleIncrementLaw (n : ℕ) (h : ℝ≥0) : Measure (Site n → ℝ) :=
  Measure.pi fun _ : Site n => gaussianReal 0 (h/2)

private theorem integral_angle_eval {n : ℕ} (h : ℝ≥0) (i : Site n) (f : ℝ → ℝ)
    (hf : Continuous f) :
    (∫ x, f (x i) ∂angleIncrementLaw n h) = ∫ y, f y ∂gaussianReal 0 (h/2) := by
  let p := measurePreserving_eval (fun _ : Site n => gaussianReal 0 (h/2)) i
  exact (integral_map p.measurable.aemeasurable hf.aestronglyMeasurable).symm.trans
    (congrArg (fun m => ∫ y, f y ∂m) p.map_eq)

def coeffMean (h : ℝ≥0) (b : Bool) : ℝ :=
  if b then 0 else Real.exp (-(h:ℝ)/4) - 1

def coeffFirst (b : Bool) : ℝ := if b then 0 else -(1/4)

def coeffSecond {n : ℕ} (i j : Site n × Bool) : ℝ :=
  if i = j ∧ i.2 = true then 1/2 else 0

theorem angleCoeff_mean {n : ℕ} (h : ℝ≥0) (i : Site n × Bool) :
    (∫ x, angleCoeff i.2 (x i.1) ∂angleIncrementLaw n h) = coeffMean h i.2 :=
  (integral_angle_eval h i.1 _ (coeff_cont _)).trans (gaussian_angle_coeff h i.2)

private lemma exp_small {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    |Real.exp (-x/4) - 1 - (-x/4)| ≤ (-x/4)^2 ∧
    |Real.exp (-x) - 1 - (-x)| ≤ (-x)^2 := by
  constructor
  · apply Real.abs_exp_sub_one_sub_id_le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · apply Real.abs_exp_sub_one_sub_id_le
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem angleCoeff_mean_error (h : ℝ≥0) (hh : (h:ℝ) ≤ 1) (b : Bool) :
    |coeffMean h b - (h:ℝ) * coeffFirst b| ≤ (h:ℝ)^2 := by
  cases b
  · simp only [coeffMean, coeffFirst, Bool.false_eq_true, ite_false]
    have hq := (exp_small (x := (h:ℝ)) h.2 hh).1
    convert hq.trans (show (-(h:ℝ)/4)^2 ≤ (h:ℝ)^2 by nlinarith [sq_nonneg (h:ℝ)]) using 2 <;> ring
  · simp [coeffMean,coeffFirst,sq_nonneg]

private lemma coeffMean_abs (h : ℝ≥0) (b : Bool) : |coeffMean h b| ≤ (h:ℝ) := by
  cases b
  · simp only [coeffMean, Bool.false_eq_true, ite_false]
    have h0 : 0 ≤ (h:ℝ) := h.2
    have hl := Real.add_one_le_exp (-(h:ℝ)/4)
    have hu := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h0) (show (0:ℝ) ≤ 4 by norm_num))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp [coeffMean]

theorem angleCoeff_pair_error {n : ℕ} (h : ℝ≥0) (hh : (h:ℝ) ≤ 1) (i j : Site n × Bool) :
    |(∫ x, angleCoeff i.2 (x i.1) * angleCoeff j.2 (x j.1) ∂angleIncrementLaw n h) -
      (h:ℝ) * coeffSecond i j| ≤ 3*(h:ℝ)^2 := by
  obtain ⟨i,b⟩ := i
  obtain ⟨j,d⟩ := j
  by_cases hij : i = j
  · subst j
    simp only [Prod.fst,Prod.snd]
    rw [integral_angle_eval h i (fun x => angleCoeff b x * angleCoeff d x)
      ((coeff_cont b).mul (coeff_cont d)), gaussian_angle_coeff_pair]
    have hq := abs_le.mp (exp_small (x := (h:ℝ)) h.2 hh).1
    have he := abs_le.mp (exp_small (x := (h:ℝ)) h.2 hh).2
    cases b <;> cases d <;> simp [coeffSecond] <;>
      first | positivity | exact abs_le.mpr ⟨by nlinarith [sq_nonneg (h:ℝ)],
        by nlinarith [sq_nonneg (h:ℝ)]⟩
  · have hi : iIndepFun (fun k (x : Site n → ℝ) => x k) (angleIncrementLaw n h) :=
      iIndepFun_pi (X := fun _ : Site n => id) (fun _ => aemeasurable_id)
    have hind := (hi.indepFun hij).comp (coeff_cont b).measurable (coeff_cont d).measurable
    have hprod := hind.integral_fun_mul_eq_mul_integral
      ((coeff_cont b).comp (continuous_apply i)).aestronglyMeasurable
      ((coeff_cont d).comp (continuous_apply j)).aestronglyMeasurable
    change (∫ x, angleCoeff b (x i) * angleCoeff d (x j) ∂angleIncrementLaw n h) =
      (∫ x, angleCoeff b (x i) ∂angleIncrementLaw n h) *
      (∫ x, angleCoeff d (x j) ∂angleIncrementLaw n h) at hprod
    change |(∫ x, angleCoeff b (x i)*angleCoeff d (x j) ∂angleIncrementLaw n h) -
      (h:ℝ)*coeffSecond (i,b) (j,d)| ≤ _
    rw [hprod, angleCoeff_mean h (i,b), angleCoeff_mean h (j,d)]
    simp [coeffSecond,hij,abs_mul]
    nlinarith [mul_le_mul (coeffMean_abs h b) (coeffMean_abs h d) (abs_nonneg _) h.2,
      sq_nonneg (h:ℝ)]

def angleVector {n : ℕ} (z : State n) (i : Site n × Bool) : State n :=
  if i.2 then siteRotation i.1 z else (0, Pi.single i.1 (z.2 i.1))

theorem physical_rotation_expansion {n : ℕ} (z : State n) (θ : Site n → ℝ) :
    rotateState (fun i => -θ i) z = z +
      ∑ i : Site n × Bool, angleCoeff i.2 (θ i.1) • angleVector z i := by
  classical
  ext j d <;> fin_cases d <;>
    simp [Fintype.sum_prod_type, Fintype.sum_bool, angleVector, angleCoeff, siteRotation,
      rotateState, undoClockRotation, quarterTurn, Finset.sum_apply, Pi.single_apply,
      Prod.fst_sum, Prod.snd_sum, ite_apply, mul_ite, Finset.sum_add_distrib] <;>
      ring_nf <;> simp [Finset.sum_add_distrib] <;> ring

theorem siteRotation_twice {n : ℕ} (i : Site n) (z : State n) :
    siteRotation i (siteRotation i z) = -angleVector z (i,false) := by
  ext j d <;> fin_cases d <;> by_cases h : i = j <;>
    simp [angleVector,siteRotation,quarterTurn,Pi.single_apply,h,ite_apply,eq_comm]

private lemma quadratic_sum_expansion {ι V : Type*} [Fintype ι] [AddCommGroup V]
    [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs : ∀ x y, B x y = B y x)
    (z : V) (a : ι → ℝ) (v : ι → V) :
    B (z + ∑ i, a i • v i) (z + ∑ i, a i • v i) / 2 =
      B z z / 2 + ∑ i, a i * B z (v i) +
        (∑ i, ∑ j, (a i * a j) * B (v i) (v j)) / 2 := by
  have huv : B (∑ i, a i • v i) z = B z (∑ i, a i • v i) := hs _ _
  have hvv : B (∑ i, a i • v i) (∑ j, a j • v j) =
      ∑ i, ∑ j, (a i * a j) * B (v i) (v j) := by
    simp [map_sum, LinearMap.sum_apply, Finset.mul_sum, mul_assoc]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hs (v j) (v i)]
  simp only [map_add,LinearMap.add_apply,huv,hvv]
  simp [map_sum]
  ring

theorem physical_quadratic_rotation_expansion {n : ℕ} (B : BilinearForm n)
    (hs : ∀ x y, B x y = B y x) (z : State n) (θ : Site n → ℝ) :
    quadraticValue B (rotateState (fun i => -θ i) z) =
      quadraticValue B z + ∑ i : Site n × Bool, angleCoeff i.2 (θ i.1) * B z (angleVector z i) +
        (∑ i : Site n × Bool, ∑ j : Site n × Bool,
          (angleCoeff i.2 (θ i.1) * angleCoeff j.2 (θ j.1)) *
            B (angleVector z i) (angleVector z j))/2 := by
  rw [physical_rotation_expansion,quadraticValue]
  exact quadratic_sum_expansion B hs z _ _

def rotationGenerator {n : ℕ} (B : BilinearForm n) (z : State n) : ℝ :=
  (1/4) * ∑ i, (B (siteRotation i z) (siteRotation i z) +
    B z (siteRotation i (siteRotation i z)))

def rotationBudget {n : ℕ} (B : BilinearForm n) (z : State n) : ℝ :=
  (∑ i : Site n × Bool, |B z (angleVector z i)|) +
  3/2 * ∑ i : Site n × Bool, ∑ j : Site n × Bool, |B (angleVector z i) (angleVector z j)|

private lemma rotationGenerator_expansion {n : ℕ} (B : BilinearForm n) (z : State n) :
    rotationGenerator B z =
      (∑ i : Site n × Bool, coeffFirst i.2 * B z (angleVector z i)) +
      (∑ i : Site n × Bool, ∑ j : Site n × Bool,
        coeffSecond i j * B (angleVector z i) (angleVector z j))/2 := by
  classical
  have row (i : Site n × Bool) : (∑ j : Site n × Bool,
      coeffSecond i j * B (angleVector z i) (angleVector z j)) =
      (if i.2 then (1/2:ℝ) * B (angleVector z i) (angleVector z i) else 0) := by
    rw [Finset.sum_eq_single i]
    · cases hb : i.2 <;> simp [coeffSecond,hb]
    · intro j _ hj
      simp [coeffSecond,Ne.symm hj]
    · simp
  simp_rw [row]
  simp only [rotationGenerator,siteRotation_twice,map_neg]
  simp [Fintype.sum_prod_type, coeffFirst,angleVector, Finset.sum_add_distrib,
    ← Finset.mul_sum,Finset.sum_neg_distrib]
  ring

private lemma integrated_quadratic_rotation {n : ℕ} (B : BilinearForm n)
    (hs : ∀ x y, B x y = B y x) (h : ℝ≥0) (z : State n) :
    (∫ θ, quadraticValue B (rotateState (fun i => -θ i) z) ∂angleIncrementLaw n h) =
    quadraticValue B z +
    (∑ i : Site n × Bool, coeffMean h i.2 * B z (angleVector z i)) +
    (∑ i : Site n × Bool, ∑ j : Site n × Bool,
      (∫ θ, angleCoeff i.2 (θ i.1)*angleCoeff j.2 (θ j.1) ∂angleIncrementLaw n h) *
        B (angleVector z i) (angleVector z j))/2 := by
  let μ := angleIncrementLaw n h
  let a (i : Site n × Bool) (θ : Site n → ℝ) := angleCoeff i.2 (θ i.1)
  let b (i : Site n × Bool) := B z (angleVector z i)
  let c (i j : Site n × Bool) := B (angleVector z i) (angleVector z j)
  have ha (i : Site n × Bool) : Continuous (a i) := (coeff_cont _).comp (continuous_apply _)
  have hi (i : Site n × Bool) : Integrable (fun θ => a i θ * b i) μ := by
    apply Integrable.mul_const
    exact Integrable.of_bound (ha i).aestronglyMeasurable 2 (ae_of_all _ fun θ => coeff_bound _ _)
  have hij (i j : Site n × Bool) : Integrable (fun θ => (a i θ * a j θ) * c i j) μ := by
    have hh : Integrable (fun θ => a i θ*a j θ) μ := by
      apply Integrable.of_bound (C := 2*2) ((ha i).mul (ha j)).aestronglyMeasurable
      filter_upwards [] with θ
      change |a i θ * a j θ| ≤ 2*2
      rw [abs_mul]
      exact mul_le_mul (coeff_bound _ _) (coeff_bound _ _) (abs_nonneg _) (by norm_num)
    exact hh.mul_const _
  have hrow i := integrable_finsetSum Finset.univ (fun j _ => hij i j)
  have hdouble := integrable_finsetSum Finset.univ (fun i _ => hrow i)
  have hsingle := integrable_finsetSum Finset.univ (fun i _ => hi i)
  have head : Integrable (fun θ => quadraticValue B z + ∑ i, a i θ*b i) μ :=
    (integrable_const (quadraticValue B z)).add hsingle
  simp_rw [physical_quadratic_rotation_expansion B hs]
  change (∫ θ, quadraticValue B z + (∑ i, a i θ * b i) +
    (∑ i, ∑ j, (a i θ*a j θ) * c i j)/2 ∂μ) = _
  rw [integral_add head (hdouble.div_const 2),
    integral_add (integrable_const (quadraticValue B z)) hsingle, integral_div, integral_const,
    integral_finsetSum _ (fun i _ => hi i), integral_finsetSum _ (fun i _ => hrow i)]
  simp only [integral_finsetSum _ (fun j _ => hij _ j), integral_mul_const, a,b,c,μ,
    angleCoeff_mean h]
  simp

private lemma weighted_sum_error {ι : Type*} [Fintype ι] (d b : ι → ℝ) (C : ℝ)
    (hd : ∀ i, |d i| ≤ C) :
    |∑ i, d i * b i| ≤ C * ∑ i, |b i| := by
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hd i) (abs_nonneg _)

/-- One-step weak consistency on the full independent Gaussian field. -/
theorem quadratic_gaussian_rotation_step {n : ℕ} (B : BilinearForm n)
    (hs : ∀ x y, B x y = B y x) (h : ℝ≥0) (hh : (h:ℝ) ≤ 1) (z : State n) :
    |(∫ θ, quadraticValue B (rotateState (fun i => -θ i) z) ∂angleIncrementLaw n h) -
      quadraticValue B z - (h:ℝ)*rotationGenerator B z| ≤ rotationBudget B z * (h:ℝ)^2 := by
  classical
  let I := Site n × Bool
  let m (i : I) := coeffMean h i.2
  let e (i j : I) := ∫ θ, angleCoeff i.2 (θ i.1)*angleCoeff j.2 (θ j.1) ∂angleIncrementLaw n h
  let b (i : I) := B z (angleVector z i)
  let c (i j : I) := B (angleVector z i) (angleVector z j)
  let d (i : I) := m i - (h:ℝ)*coeffFirst i.2
  let f (i j : I) := e i j - (h:ℝ)*coeffSecond i j
  have hl := weighted_sum_error d b ((h:ℝ)^2) (fun i => angleCoeff_mean_error h hh i.2)
  have hr : |∑ i, ∑ j, f i j * c i j| ≤ (3*(h:ℝ)^2) * ∑ i,∑ j, |c i j| := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => weighted_sum_error (f i) (c i) _ (angleCoeff_pair_error h hh i)
  rw [integrated_quadratic_rotation B hs,rotationGenerator_expansion]
  change |quadraticValue B z + (∑ i, m i * b i) + (∑ i,∑ j,e i j * c i j)/2 -
    quadraticValue B z - (h:ℝ)*((∑ i : I, coeffFirst i.2*b i) +
     (∑ i : I,∑ j : I, coeffSecond i j * c i j)/2)| ≤ _
  have idL : (∑ i, d i*b i) = (∑ i, m i * b i) - (h:ℝ) * ∑ i : I,coeffFirst i.2*b i := by
    simp [d,sub_mul,Finset.sum_sub_distrib,mul_assoc,Finset.mul_sum]
  have idR : (∑ i, ∑ j, f i j*c i j) =
      (∑ i,∑ j,e i j * c i j) - (h:ℝ)*(∑ i : I,∑ j : I, coeffSecond i j*c i j) := by
    simp [f,sub_mul,Finset.sum_sub_distrib,mul_assoc,Finset.mul_sum]
  have hid : quadraticValue B z + (∑ i, m i * b i) + (∑ i,∑ j,e i j * c i j)/2 -
      quadraticValue B z - (h:ℝ)*((∑ i : I, coeffFirst i.2*b i) +
       (∑ i : I,∑ j : I, coeffSecond i j*c i j)/2) =
      (∑ i, d i*b i) + (∑ i,∑ j,f i j*c i j)/2 := by rw [idL,idR]; ring
  rw [hid]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  change _ ≤ ((∑ i, |b i|) + 3/2*(∑ i,∑ j,|c i j|)) * (h:ℝ)^2
  linarith

theorem continuous_rotationBudget {n : ℕ} (B : BilinearForm n) : Continuous (rotationBudget B) := by
  have hv (i : Site n × Bool) : Continuous (fun z : State n => angleVector z i) := by
    obtain ⟨i,b⟩ := i
    cases b
    · have he (z : State n) : angleVector z (i,false) = -siteRotation i (siteRotation i z) := by
        rw [siteRotation_twice,neg_neg]
      simp_rw [he]
      exact ((continuous_siteRotation i).comp (continuous_siteRotation i)).neg
    · exact continuous_siteRotation i
  unfold rotationBudget
  apply Continuous.add
  · exact continuous_finsetSum _ fun i _ =>
      ((continuous_bilinear_state B).comp (continuous_id.prodMk (hv i))).abs
  · apply continuous_const.mul
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_bilinear_state B).comp ((hv i).prodMk (hv j))).abs

end H2Path.Model.ResearchQuestion
