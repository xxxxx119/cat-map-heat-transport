import H2Analysis.ReferenceFixed

noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators

namespace H2Path.Model

private def referenceVelocityLinear {n : ℕ} (ω : ℝ) (a : Site n → ℝ) :
    State n →ₗ[ℝ] State n where
  toFun := referenceVelocity ω a
  map_add' z v := by
    ext i d <;> by_cases hd : d = 0 <;>
      simp [referenceVelocity,elasticForce,undoClockRotation,hd] <;> ring
  map_smul' c z := by
    ext i d <;> by_cases hd : d = 0 <;>
      simp [referenceVelocity,elasticForce,undoClockRotation,hd] <;> ring

/-- At each fixed time the actual gauged reference is linear in its initial state. -/
def referenceCurveLinear {n : ℕ} (ω : ℝ) (θ : ℝ → Site n → ℝ)
    (hθ : ∀ i, Continuous (fun t => θ t i)) (T : ℝ) (hT : 0 ≤ T)
    (s : ℝ) (hs : s ∈ Icc 0 T) : State n →ₗ[ℝ] State n where
  toFun z := referenceCurve ω θ hθ z T hT s
  map_add' z v := by
    let u := fun z => referenceCurve ω θ hθ z T hT
    have h0 : u z 0 + u v 0 = z+v := by simp [u,referenceCurve_initial]
    apply Eq.symm
    apply referenceCurve_unique ω θ hθ (z+v) T hT (fun t => u z t + u v t) h0 _ hs
    intro t ht
    have h := (referenceCurve_solves ω θ hθ z T hT t ht).add (referenceCurve_solves ω θ hθ v T hT t ht)
    change HasDerivWithinAt _ ((referenceVelocityLinear ω (θ t)) (u z t + u v t)) _ _
    rw [map_add]
    exact h
  map_smul' c z := by
    let u := referenceCurve ω θ hθ z T hT
    have h0 : c • u 0 = c • z := by simp [u,referenceCurve_initial]
    apply Eq.symm
    apply referenceCurve_unique ω θ hθ (c • z) T hT (fun t => c • u t) h0 _ hs
    intro t ht
    have h := (referenceCurve_solves ω θ hθ z T hT t ht).const_smul c
    change HasDerivWithinAt _ ((referenceVelocityLinear ω (θ t)) (c • u t)) _ _
    rw [map_smul]
    exact h

/-- The concrete coefficient arrays in fourthMoment represent every real linear
functional on the finite-dimensional position-momentum space. -/
theorem exists_linearEval {n : ℕ} (L : State n →ₗ[ℝ] ℝ) :
    ∃ a : State n, ∀ z : State n, linearEval a z = L z := by
  classical
  let e (i : Site n) (d : Fin 2) : Field n := Pi.single i (Pi.single d 1)
  let q (i : Site n) (d : Fin 2) : State n := (e i d,0)
  let p (i : Site n) (d : Fin 2) : State n := (0,e i d)
  refine ⟨(fun i d => L (q i d), fun i d => L (p i d)), ?_⟩
  intro z
  have he : (∑ i, ∑ d, (z.1 i d • q i d + z.2 i d • p i d)) = z := by
    ext j k <;> fin_cases k <;>
      simp [q,p,e,Finset.sum_apply,Pi.single_apply,Prod.fst_sum,Prod.snd_sum,
        ite_apply]
  rw [← he, map_sum]
  conv_lhs => rw [he]
  simp [linearEval,mul_comm]

private theorem linear_second_moment {ω : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (hl : legalInitial ω laws ρ) {K : ℝ}
    (hK : ∀ (n : ℕ) (a : State n), (∀ z : State n, (linearEval a z)^2 ≤ 2*totalEnergy ω z) →
      (∫ w : Sample n, |linearEval a w.1|^4 ∂(laws n : Measure (Sample n))) ≤ K)
    {n : ℕ} (L : State n →ₗ[ℝ] ℝ) (hL : ∀ z, (L z)^2 ≤ 2*totalEnergy ω z) :
    (∫ z, (L z)^2 ∂slowLaw laws n) ≤ 1+K := by
  obtain ⟨a,ha⟩ := exists_linearEval L
  have hfour := hK n a (fun z => ha z ▸ hL z)
  simp_rw [ha] at hfour
  let X := fun w : Sample n => L w.1
  let μ := (laws n : Measure (Sample n))
  have hm : Measurable X := L.continuous_of_finiteDimensional.measurable.comp measurable_fst
  have hb : ∀ᵐ w ∂μ, |X w| ≤ Real.sqrt (2*size n) := by
    filter_upwards [(hl.2.1 n).1] with w hw
    exact Real.le_sqrt_of_sq_le (by simpa [sq_abs, X, hw.1] using hL w.1)
  have hi : Integrable (fun w => |X w|^4) μ :=
    Integrable.of_bound (((continuous_abs.measurable.comp hm).pow_const 4).aestronglyMeasurable) ((Real.sqrt (2*size n))^4)
      (hb.mono fun w hw => by simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) hw 4)
  rw [show slowLaw laws n = μ.map Prod.fst from rfl,integral_map measurable_fst.aemeasurable
    ((L.continuous_of_finiteDimensional.measurable.pow_const 2).aestronglyMeasurable)]
  calc
    _ ≤ ∫ w, (1+|X w|^4) ∂μ := by
      apply integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _)) ((integrable_const 1).add hi)
      apply ae_of_all; intro w
      change (X w)^2 ≤ 1+|X w|^4
      rw [show |X w|^4 = ((X w)^2)^2 by rw [← sq_abs (X w)]; ring_nf]
      nlinarith [sq_nonneg ((X w)^2-1/2)]
    _ ≤ 1+K := by rw [integral_add (integrable_const _) hi]; simpa using hfour

/-- Condition on any entire deterministic angle path. The second moment of
every normalized energy-dual functional of the evolved state is bounded uniformly. -/
theorem referenceCurve_dual_second_moment {ω : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (hl : legalInitial ω laws ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (L : State n →ₗ[ℝ] ℝ),
      (∀ u, (L u)^2 ≤ 2*totalEnergy ω u) →
      ∀ (θ : ℝ → Site n → ℝ) (hθ : ∀ i, Continuous (fun t => θ t i)) (T : ℝ) (hT : 0 ≤ T)
        (s : ℝ) (_hs : s ∈ Icc 0 T),
      (∫ z, (L (referenceCurve ω θ hθ z T hT s))^2 ∂slowLaw laws n) ≤ C := by
  obtain ⟨K,hK,hfour⟩ := hl.2.2.2.2
  refine ⟨1+K,by linarith,?_⟩
  intro n L hL θ hθ T hT s hs
  apply linear_second_moment hl hfour (L.comp (referenceCurveLinear ω θ hθ T hT s hs))
  intro z
  exact (hL (referenceCurve ω θ hθ z T hT s)).trans_eq
    (congrArg (2*·) (referenceCurve_totalEnergy ω θ hθ z T hT hs))

private def momentumProbe {n : ℕ} (i : Site n) (d : Fin 2) : State n →ₗ[ℝ] ℝ where
  toFun z := z.2 i d
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def forceProbe {n : ℕ} (ω : ℝ) (i : Site n) (d : Fin 2) : State n →ₗ[ℝ] ℝ where
  toFun z := elasticForce ω z.1 i d
  map_add' z v := by simp [elasticForce]; ring
  map_smul' c z := by simp [elasticForce]; ring

private theorem component_energy {n : ℕ} (ω : ℝ) (z : State n) (i : Site n) (d : Fin 2) :
    (z.2 i d)^2 + (z.1 i d-z.1 (prev i) d)^2 + (ω*z.1 i d)^2 ≤ 2*totalEnergy ω z := by
  have e (i : Site n) : 0 ≤ energyAt ω z i := by unfold energyAt; positivity
  have hi : energyAt ω z i ≤ totalEnergy ω z :=
    Finset.single_le_sum (fun j _ => e j) (Finset.mem_univ i)
  have hd : (z.2 i d)^2 + (z.1 i d-z.1 (prev i) d)^2 + ω^2*(z.1 i d)^2 ≤
      ∑ k, ((z.2 i k)^2 + (z.1 i k-z.1 (prev i) k)^2 + ω^2*(z.1 i k)^2) :=
    Finset.single_le_sum (f := fun k => (z.2 i k)^2 + (z.1 i k-z.1 (prev i) k)^2 + ω^2*(z.1 i k)^2)
      (fun _ _ => by positivity) (Finset.mem_univ d)
  unfold energyAt at hi
  nlinarith only [hi, hd]

private theorem force_dual {n : ℕ} (ω : ℝ) (z : State n) (i : Site n) (d : Fin 2) :
    (elasticForce ω z.1 i d/(2+|ω|))^2 ≤ 2*totalEnergy ω z := by
  let R := Real.sqrt (2*totalEnergy ω z)
  let b := fun j : Site n => z.1 j d-z.1 (prev j) d
  have he : 0 ≤ totalEnergy ω z := by unfold totalEnergy energyAt; positivity
  have hR : R^2 = 2*totalEnergy ω z := Real.sq_sqrt (by positivity)
  have hb (j : Site n) : |b j| ≤ R := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    dsimp [b]
    nlinarith only [component_energy ω z j d,sq_nonneg (z.2 j d),sq_nonneg (ω*z.1 j d)]
  have hq : |ω*z.1 i d| ≤ R := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    nlinarith only [component_energy ω z i d,sq_nonneg (z.2 i d),sq_nonneg (b i)]
  have hforce : elasticForce ω z.1 i d = b (next i) - b i - ω*(ω*z.1 i d) := by
    simp [b,elasticForce,prev_next]; ring
  have hden : 0 < 2+|ω| := by positivity
  have hle : |elasticForce ω z.1 i d/(2+|ω|)| ≤ R := by
    rw [abs_div, abs_of_pos hden,div_le_iff₀ hden,hforce]
    have h₁ := abs_sub (b (next i)) (b i)
    have h₂ := abs_sub (b (next i) - b i) (ω*(ω*z.1 i d))
    rw [abs_mul ω] at h₂
    nlinarith only [h₁,h₂,hb (next i),hb i,mul_le_mul_of_nonneg_left hq (abs_nonneg ω)]
  simpa only [sq_abs,hR] using pow_le_pow_left₀ (abs_nonneg _) hle 2

private theorem dual_sq_integrable {ω : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (hl : legalInitial ω laws ρ) {n : ℕ} (L : State n →ₗ[ℝ] ℝ)
    (hL : ∀ z, (L z)^2 ≤ 2*totalEnergy ω z) :
    Integrable (fun z => (L z)^2) (slowLaw laws n) := by
  apply Integrable.of_bound (L.continuous_of_finiteDimensional.pow 2).aestronglyMeasurable (2*size n)
  apply ae_map_iff measurable_fst.aemeasurable ?_ |>.mpr
  · filter_upwards [(hl.2.1 n).1] with w hw
    simpa [Real.norm_eq_abs,hw.1] using hL w.1
  · exact measurableSet_le ((L.continuous_of_finiteDimensional.pow 2).norm.measurable) measurable_const

/-- Site momentum and harmonic-force second moments are uniformly bounded under
the slow law for every fixed entire driver, physical time and chain size. -/
theorem referenceCurve_local_second_moments {ω : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (hl : legalInitial ω laws ρ) (_hω : 0 < ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (θ : ℝ → Site n → ℝ) (hθ : ∀ i, Continuous (fun t => θ t i))
      (T : ℝ) (hT : 0 ≤ T) (s : ℝ) (_hs : s ∈ Icc 0 T) (i : Site n) (d : Fin 2),
      let v := fun z => referenceCurve ω θ hθ z T hT s
      Integrable (fun z => ((v z).2 i d)^2) (slowLaw laws n) ∧
      (∫ z, ((v z).2 i d)^2 ∂slowLaw laws n) ≤ C ∧
      Integrable (fun z => (elasticForce ω (v z).1 i d)^2) (slowLaw laws n) ∧
      (∫ z, (elasticForce ω (v z).1 i d)^2 ∂slowLaw laws n) ≤ C := by
  obtain ⟨K,hK,hall⟩ := referenceCurve_dual_second_moment hl
  let D := 2+|ω|
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨max K (D^2*K),hK.trans (le_max_left _ _),?_⟩
  intro n θ hθ T hT s hs i d
  let U := referenceCurveLinear ω θ hθ T hT s hs
  let A := momentumProbe i d
  let B := D⁻¹ • forceProbe ω i d
  have hA (z : State n) : (A z)^2 ≤ 2*totalEnergy ω z := by
    change (z.2 i d)^2 ≤ _
    nlinarith only [component_energy ω z i d,sq_nonneg (z.1 i d-z.1 (prev i) d),sq_nonneg (ω*z.1 i d)]
  have hB (z : State n) : (B z)^2 ≤ 2*totalEnergy ω z := by
    change (D⁻¹ * elasticForce ω z.1 i d)^2 ≤ _
    simpa only [div_eq_mul_inv,mul_comm,D] using force_dual ω z i d
  have hint (L : State n →ₗ[ℝ] ℝ) (hL : ∀ z, (L z)^2 ≤ 2*totalEnergy ω z) :
      Integrable (fun z => (L (U z))^2) (slowLaw laws n) :=
    dual_sq_integrable hl (L.comp U) (fun z => (hL (U z)).trans_eq
      (congrArg (2*·) (referenceCurve_totalEnergy ω θ hθ z T hT hs)))
  have eqF : (fun z => (elasticForce ω (U z).1 i d)^2) = fun z => D^2*(B (U z))^2 := by
    funext z
    change _ = D^2*(D⁻¹*elasticForce ω (U z).1 i d)^2
    field_simp [hD.ne']
  refine ⟨hint A hA,(hall n A hA θ hθ T hT s hs).trans (le_max_left _ _),?_,?_⟩
  · change Integrable (fun z => (elasticForce ω (U z).1 i d)^2) _
    rw [eqF]; exact (hint B hB).const_mul _
  · change (∫ z, (elasticForce ω (U z).1 i d)^2 ∂slowLaw laws n) ≤ _
    rw [eqF,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hall n B hB θ hθ T hT s hs) (sq_nonneg D)).trans (le_max_right _ _)

/-- Pinning also controls each unscaled position coordinate uniformly. -/
theorem referenceCurve_position_second_moment {ω : ℝ} {laws : Laws} {ρ : ProbabilityMeasure ℝ}
    (hl : legalInitial ω laws ρ) (hω : 0 < ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (θ : ℝ → Site n → ℝ) (hθ : ∀ i, Continuous (fun t => θ t i))
      (T : ℝ) (hT : 0 ≤ T) (s : ℝ) (_hs : s ∈ Icc 0 T) (i : Site n) (d : Fin 2),
      let v := fun z => referenceCurve ω θ hθ z T hT s
      Integrable (fun z => ((v z).1 i d)^2) (slowLaw laws n) ∧
      (∫ z, ((v z).1 i d)^2 ∂slowLaw laws n) ≤ C := by
  obtain ⟨K,hK,hall⟩ := referenceCurve_dual_second_moment hl
  refine ⟨(ω⁻¹)^2*K, mul_nonneg (sq_nonneg _) hK, ?_⟩
  intro n θ hθ T hT s hs i d
  let U := referenceCurveLinear ω θ hθ T hT s hs
  let q : State n →ₗ[ℝ] ℝ :=
    { toFun := fun z => z.1 i d, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let L := ω • q
  have hL (z : State n) : (L z)^2 ≤ 2*totalEnergy ω z := by
    change (ω*z.1 i d)^2 ≤ _
    nlinarith only [component_energy ω z i d,sq_nonneg (z.2 i d),sq_nonneg (z.1 i d-z.1 (prev i) d)]
  have hi := dual_sq_integrable hl (L.comp U) (fun z => (hL (U z)).trans_eq
    (congrArg (2*·) (referenceCurve_totalEnergy ω θ hθ z T hT hs)))
  have he : (fun z => ((U z).1 i d)^2) = fun z => (ω⁻¹)^2*(L (U z))^2 := by
    funext z
    change _ = (ω⁻¹)^2*(ω*(U z).1 i d)^2
    field_simp [hω.ne']
  change Integrable (fun z => ((U z).1 i d)^2) _ ∧ (∫ z, ((U z).1 i d)^2 ∂_) ≤ _
  rw [he,integral_const_mul]
  exact ⟨hi.const_mul _,mul_le_mul_of_nonneg_left (hall n L hL θ hθ T hT s hs) (sq_nonneg _)⟩

end H2Path.Model
