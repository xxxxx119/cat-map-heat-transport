import H2Analysis.StrongDriver

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace H2Path.Model

/-- Wiener values at every integer mesh time from 0 through L. -/
abbrev WienerGrid (L : ℕ) := Fin (L+1) → ℝ

def wienerGrid (L : ℕ) (u : WienerPath) (k : Fin (L+1)) : ℝ := u (k.val : ℝ≥0)

theorem measurable_wienerGrid (L : ℕ) : Measurable (wienerGrid L) :=
  Measurable.of_eval (fun k => (continuous_eval_const (k.val : ℝ≥0)).measurable)

def wienerGridLaw (L : ℕ) : Measure (WienerGrid L) :=
  (wienerLaw : Measure WienerPath).map (wienerGrid L)

/-- The finite target is a jointly Gaussian vector, including its deterministic time-zero coordinate. -/
theorem wienerGridLaw_isGaussian (L : ℕ) : IsGaussian (wienerGridLaw L) := by
  let I : Finset (Fin (L+1)) := Finset.univ
  let F : (I → ℝ) →L[ℝ] WienerGrid L := ContinuousLinearMap.pi (fun k => ContinuousLinearMap.proj ⟨k,Finset.mem_univ _⟩)
  have h := wienerLaw_isBrownian.toIsPreBrownianReal.isGaussianProcess.comp_right
    (fun k : Fin (L+1) => (k.val : ℝ≥0))
  exact ((h.hasGaussianLaw I).map F).isGaussian_map

theorem wienerGridLaw_eval (L : ℕ) (k : Fin (L+1)) :
    (wienerGridLaw L).map (fun v => v k) = gaussianReal 0 (k.val : ℝ≥0) := by
  rw [wienerGridLaw,Measure.map_map (measurable_pi_apply k) (measurable_wienerGrid L)]
  exact (wienerLaw_isBrownian.hasLaw_eval (k.val : ℝ≥0)).map_eq

theorem wienerGridLaw_covariance (L : ℕ) (k l : Fin (L+1)) :
    covariance (fun v => v k) (fun v => v l) (wienerGridLaw L) = min (k.val:ℝ) (l.val:ℝ) := by
  rw [wienerGridLaw,covariance_map_fun (measurable_pi_apply k).aestronglyMeasurable
    (measurable_pi_apply l).aestronglyMeasurable (measurable_wienerGrid L).aemeasurable]
  exact wienerLaw_isBrownian.covariance_eval (k.val:ℝ≥0) (l.val:ℝ≥0)

/-- Lift an arbitrary coupling through a measurable observation of a standard Borel
path. The conditional distribution is that of the genuine path given its observation. -/
theorem lift_observed_coupling {A S B : Type*} [MeasurableSpace A] [MeasurableSpace S]
    [MeasurableEq S] [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
    (μ : ProbabilityMeasure (A × S)) (β : ProbabilityMeasure B) (g : B → S)
    (hg : Measurable g) (hm : (μ : Measure (A × S)).snd = (β : Measure B).map g) :
    ∃ ν : ProbabilityMeasure (A × B),
      (ν : Measure (A × B)).map (fun x => (x.1,g x.2)) = μ ∧
      (ν : Measure (A × B)).snd = β := by
  let graph := fun w : B => (g w,w)
  have hgraph : Measurable graph := hg.prodMk measurable_id
  let η := (β : Measure B).map graph
  let K := η.condKernel
  let κ : Measure ((A × S) × B) := (μ : Measure (A × S)) ⊗ₘ K.comap Prod.snd measurable_snd
  let f := fun x : (A × S) × B => (x.1.2,x.2)
  let j := fun x : (A × S) × B => (x.1.1,x.2)
  have hf : Measurable f := measurable_fst.snd.prodMk measurable_snd
  have hj : Measurable j := measurable_fst.fst.prodMk measurable_snd
  have hηfst : η.fst = (β : Measure B).map g := by
    change ((β : Measure B).map graph).map Prod.fst = _
    rw [Measure.map_map measurable_fst hgraph]; rfl
  have hηsnd : η.snd = (β : Measure B) := by
    change ((β : Measure B).map graph).map Prod.snd = _
    rw [Measure.map_map measurable_snd hgraph]; exact Measure.map_id
  have hprod : κ.map f = (μ : Measure (A × S)).snd ⊗ₘ K := by
    ext s hs
    rw [Measure.map_apply hf hs, Measure.compProd_apply hs,
      Measure.snd, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_snd]
    exact Measure.compProd_apply (hs.preimage hf)
  have hfη : κ.map f = η := hprod.trans (by rw [hm, ← hηfst]; exact η.disintegrate K)
  have hgood : ∀ᵐ x ∂κ, g x.2 = x.1.2 := by
    apply ae_of_ae_map (p := fun y : S × B => g y.2 = y.1) hf.aemeasurable
    rw [hfη]
    exact (ae_map_iff hgraph.aemeasurable (measurableSet_eq_fun (hg.comp measurable_snd) measurable_fst)).mpr
      (Filter.Eventually.of_forall fun _ => rfl)
  let ν : ProbabilityMeasure (A × B) := ⟨κ.map j, (Measure.isProbabilityMeasure_map_iff hj.aemeasurable).mpr inferInstance⟩
  refine ⟨ν,?_,?_⟩
  · change (κ.map j).map _ = _
    have hp : Measurable fun x : A × B => (x.1,g x.2) := measurable_fst.prodMk (hg.comp measurable_snd)
    rw [Measure.map_map hp hj]
    refine (Measure.map_congr ?_).trans (Measure.fst_compProd _ _)
    filter_upwards [hgood] with x hx
    exact Prod.ext rfl hx
  · change (κ.map j).map Prod.snd = _
    rw [Measure.map_map measurable_snd hj]
    calc
      _ = (κ.map f).map Prod.snd := (Measure.map_map measurable_snd hf).symm
      _ = _ := by rw [hfη]; exact hηsnd

private def gridAt {L : ℕ} (v : WienerGrid L) (k : ℕ) : ℝ :=
  if h : k < L+1 then v ⟨k,h⟩ else 0

/-- The same finite maximum as gridSquared expressed on the finite-dimensional coupling. -/
def skeletonSquared (L : ℕ) (x : Plane × WienerGrid L) : ℝ≥0∞ :=
  (Finset.range (L+1)).sup fun k => ENNReal.ofReal ((
    (∑ i ∈ Finset.range k, siteHistory x.1 i) - gridAt x.2 k / Real.sqrt 2)^2)

theorem measurable_skeletonSquared (L : ℕ) : Measurable (skeletonSquared L) := by
  have hterm (k : ℕ) : Measurable fun x : Plane × WienerGrid L =>
      ENNReal.ofReal (((∑ i ∈ Finset.range k, siteHistory x.1 i) - gridAt x.2 k / Real.sqrt 2)^2) := by
    have hsum : Measurable fun x : Plane × WienerGrid L => ∑ i ∈ Finset.range k, siteHistory x.1 i :=
      Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp (measurable_siteHistory.comp measurable_fst)
    have he : Measurable fun x : Plane × WienerGrid L => gridAt x.2 k := by
      by_cases h : k < L+1
      · simpa [gridAt,h,Function.comp_def] using (measurable_pi_apply (⟨k,h⟩ : Fin (L+1))).comp (measurable_snd (α := Plane))
      · simp [gridAt,h]
    exact ENNReal.measurable_ofReal.comp ((hsum.sub (he.div_const _)).pow_const 2)
  unfold skeletonSquared
  generalize Finset.range (L+1) = S
  induction S using Finset.induction_on with
  | empty => simp
  | insert k S hk ih => simp only [Finset.sup_insert]; exact (hterm k).max ih

theorem skeletonSquared_eq_gridSquared (L : ℕ) (w : Plane × WienerPath) :
    skeletonSquared L (w.1,wienerGrid L w.2) = gridSquared L w := by
  unfold skeletonSquared gridSquared
  apply Finset.sup_congr rfl
  intro k hk
  simp [gridAt,Finset.mem_range.mp hk,wienerGrid]

/-- Exact Wiener mesh law and strong approximation bound at every finite horizon. -/
def oneSiteSkeletonApprox : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, ∃ μ : ProbabilityMeasure (Plane × WienerGrid L),
    (μ : Measure (Plane × WienerGrid L)).fst = Measure.pi (fun _ : Fin 2 => coordinateHaar) ∧
    (μ : Measure (Plane × WienerGrid L)).snd = wienerGridLaw L ∧
    (∫⁻ x, skeletonSquared L x ∂(μ : Measure (Plane × WienerGrid L))) ≤
      ENNReal.ofReal (C*(1+Real.log (2+(L:ℝ)))^4)

theorem oneSiteStrongApprox_of_skeleton (H : oneSiteSkeletonApprox) : oneSiteStrongApprox := by
  obtain ⟨C,hC,hall⟩ := H
  refine ⟨C,hC,fun L => ?_⟩
  obtain ⟨μ,hy,hg,hcost⟩ := hall L
  obtain ⟨ν,hμ,hB⟩ := lift_observed_coupling μ wienerLaw (wienerGrid L) (measurable_wienerGrid L) hg
  have hf : Measurable fun x : Plane × WienerPath => (x.1,wienerGrid L x.2) :=
    measurable_fst.prodMk ((measurable_wienerGrid L).comp measurable_snd)
  refine ⟨ν,?_,hB,?_⟩
  · have h := congrArg (Measure.map (Prod.fst : Plane × WienerGrid L → Plane)) hμ
    rw [Measure.map_map measurable_fst hf] at h
    exact h.trans hy
  · have h := lintegral_map (measurable_skeletonSquared L) hf (μ := (ν : Measure (Plane × WienerPath)))
    rw [hμ] at h
    simpa only [skeletonSquared_eq_gridSquared] using h.symm.trans_le hcost

theorem oneSiteSkeletonApprox_of_strong (H : oneSiteStrongApprox) : oneSiteSkeletonApprox := by
  obtain ⟨C,hC,hall⟩ := H
  refine ⟨C,hC,fun L => ?_⟩
  obtain ⟨ν,hy,hB,hcost⟩ := hall L
  let f := fun x : Plane × WienerPath => (x.1,wienerGrid L x.2)
  have hf : Measurable f := measurable_fst.prodMk ((measurable_wienerGrid L).comp measurable_snd)
  let μ : ProbabilityMeasure (Plane × WienerGrid L) := ν.map f
  refine ⟨μ,?_,?_,?_⟩
  · change (((ν : Measure _).map f).map Prod.fst) = _
    rw [Measure.map_map measurable_fst hf]
    exact hy
  · change (((ν : Measure _).map f).map Prod.snd) = _
    rw [Measure.map_map measurable_snd hf]
    change (ν : Measure (Plane × WienerPath)).map ((wienerGrid L) ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_wienerGrid L) measurable_snd]
    exact congrArg (fun m : Measure WienerPath => m.map (wienerGrid L)) hB
  · change (∫⁻ x, skeletonSquared L x ∂(ν : Measure _).map f) ≤ _
    rw [lintegral_map (measurable_skeletonSquared L) hf]
    simpa only [f,skeletonSquared_eq_gridSquared] using hcost

/-- The continuous-path assertion is exactly equivalent to its finite-grid coupling assertion. -/
theorem oneSiteStrongApprox_iff_skeleton : oneSiteStrongApprox ↔ oneSiteSkeletonApprox :=
  ⟨oneSiteSkeletonApprox_of_strong, oneSiteStrongApprox_of_skeleton⟩

end H2Path.Model
