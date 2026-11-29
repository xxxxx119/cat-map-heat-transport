import H2Analysis.PhysicalSupply
import H2Analysis.DriverMesh
import H2Analysis.WienerOscillation

noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal Topology BigOperators

namespace H2Path.Model

/-- Squared Wiener oscillation across all unit cells below L. -/
def driverCellMaximum (L : ℕ) (b : WienerPath) : ℝ≥0∞ :=
  ⨆ j : Fin L, wienerCellPower 2 j.val b

theorem measurable_driverCellMaximum (L : ℕ) : Measurable (driverCellMaximum L) :=
  Measurable.iSup fun j : Fin L => measurable_wienerCellPower 2 j.val

/-- A sitewise, time-independent majorant in physical angular units. -/
def coupledAngleEnvelope (ε : ℝ) (L : ℕ) (v : Plane × WienerPath) : ℝ≥0∞ :=
  ENNReal.ofReal (3*ε) * (9 + gridSquared L v + driverCellMaximum L v.2)

theorem measurable_coupledAngleEnvelope (ε : ℝ) (L : ℕ) : Measurable (coupledAngleEnvelope ε L) :=
  measurable_const.mul ((measurable_const.add (measurable_gridSquared L)).add
    ((measurable_driverCellMaximum L).comp measurable_snd))

/-- Pointwise physical squared angle error below L microcells. The reference path
is normalized with the one-site variance one half. -/
theorem clockAngle_sq_le_envelope (y : Plane) (b : WienerPath) {ε σ s : ℝ}
    (hε : 0 < ε) (hσ : σ ∈ unitInterval) (hs : 0 ≤ s) (L : ℕ) (hL : s/ε < L) :
    ENNReal.ofReal ((clockAngle y ε σ s - Real.sqrt ε*b (s/ε).toNNReal/Real.sqrt 2)^2) ≤
      coupledAngleEnvelope ε L (y,b) := by
  let u := s/ε
  let k := ⌊u⌋₊
  have hu : 0 ≤ u := div_nonneg hs hε.le
  have hk : (k:ℝ) ≤ u := Nat.floor_le hu
  have hkL : k < L := (Nat.floor_lt hu).mpr hL
  let g := orbitPartialSum y k - b (k:ℝ≥0)/Real.sqrt 2
  let d := b u.toNNReal - b (k:ℝ≥0)
  let e := clockAngle y ε σ s - Real.sqrt ε*b u.toNNReal/Real.sqrt 2
  have h0 := clockAngle_standardBrownian_interpolate y (fun t => b t.toNNReal) hε hσ hs
  have he : |e| ≤ Real.sqrt ε * (3+|g|+|d|/Real.sqrt 2) := by
    simpa only [Real.toNNReal_natCast] using h0
  have h_one : 1 ≤ Real.sqrt 2 := by norm_num
  have hdiv : |d|/Real.sqrt 2 ≤ |d| := div_le_self (abs_nonneg _) h_one
  have h1 : |e| ≤ Real.sqrt ε * (3+|g|+|d|) :=
    he.trans (mul_le_mul_of_nonneg_left (by linarith [hdiv]) (Real.sqrt_nonneg ε))
  have h2 : e^2 ≤ 3*ε*(9+g^2+d^2) := by
    have hsq := pow_le_pow_left₀ (abs_nonneg e) h1 2
    rw [sq_abs, mul_pow, Real.sq_sqrt hε.le] at hsq
    have h3 : (3+|g|+|d|)^2 ≤ 3*(9+g^2+d^2) := by
      nlinarith [sq_nonneg (3-|g|),sq_nonneg (3-|d|),sq_nonneg (|g|-|d|),sq_abs g,sq_abs d]
    nlinarith [mul_le_mul_of_nonneg_left h3 hε.le]
  have hg : ENNReal.ofReal (g^2) ≤ gridSquared L (y,b) :=
    Finset.le_sup (f := fun j => ENNReal.ofReal ((orbitPartialSum y j-b (j:ℝ≥0)/Real.sqrt 2)^2))
      (Finset.mem_range.mpr (show k < L+1 by omega))
  let t : ℝ≥0 := (u-(k:ℝ)).toNNReal
  have ht : t ∈ Icc (0:ℝ≥0) 1 := by
    refine ⟨zero_le,?_⟩
    change (u-(k:ℝ)).toNNReal ≤ 1
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (sub_nonneg.mpr hk)]
    push_cast
    linarith [Nat.lt_floor_add_one u]
  have htime : (k:ℝ≥0)+t = u.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_add, Real.coe_toNNReal u hu, show (t:ℝ) = u-(k:ℝ) from Real.coe_toNNReal _ (sub_nonneg.mpr hk)]
    push_cast
    ring
  have hd : ENNReal.ofReal (d^2) ≤ driverCellMaximum L b := by
    have ht' := le_iSup (fun v : Icc (0:ℝ≥0) 1 => edist (b ((k:ℝ≥0)+v)) (b k)^2) (⟨t,ht⟩ : Icc (0:ℝ≥0) 1)
    have hj := le_iSup (fun j : Fin L => wienerCellPower 2 j.val b) (⟨k,hkL⟩ : Fin L)
    apply le_trans (b := wienerCellPower 2 k b) _ hj
    change ENNReal.ofReal (d^2) ≤ wienerCellPower 2 k b
    change edist (b ((k:ℝ≥0)+t)) (b k)^2 ≤ wienerCellPower 2 k b at ht'
    rw [htime, edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs] at ht'
    exact ht'
  apply le_trans (ENNReal.ofReal_le_ofReal h2)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (sq_nonneg _),
    ENNReal.ofReal_add (by norm_num) (sq_nonneg _)]
  unfold coupledAngleEnvelope
  gcongr
  norm_num

/-- On the selected full law a common full-measure set controls all physical times
and all sites simultaneously, including clocks dependent on slow or fast data. -/
theorem physicalJoint_angle_majorant (hA : oneSiteStrongApprox) {ω : ℝ} {laws : Laws}
    {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (ε : ℕ → ℝ)
    (T : ℝ) (n : ℕ) (he : 0 < ε n) :
    ∀ᵐ x ∂(physicalJoint hA laws ε T n : Measure (DrivenSample n)),
      ∀ i : Site n, ∀ s ∈ Icc 0 ((size n)^2*T),
      ENNReal.ofReal ((clockAngle (x.1.2.1 i) (ε n) x.1.2.2 s - wienerAngle (ε n) x.2 s i)^2) ≤
        coupledAngleEnvelope (ε n) (meshHorizon n (ε n) T) (x.1.2.1 i,x.2 i) := by
  filter_upwards [fastDriverJoint_ae_original (laws n) (physicalKernel hA ε T n) (hl.2.1 n).1] with x hx
  intro i s hs
  apply clockAngle_sq_le_envelope _ _ he hx.2 hs.1
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right hs.2 he.le)
  dsimp [meshHorizon]
  push_cast
  linarith [Nat.le_ceil ((size n)^2*T/ε n)]

/-- Conditional on the single-site grid approximation, the measured angular majorant
has a site-averaged expectation controlled at every chain size and horizon. -/
theorem physicalJoint_average_angle_cost (hA : oneSiteStrongApprox) {ω : ℝ} {laws : Laws}
    {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (ε : ℕ → ℝ)
    (T : ℝ) (n m : ℕ) (hm : 2 ≤ m) :
    let L := meshHorizon n (ε n) T
    (∑ i : Site n, ∫⁻ x, coupledAngleEnvelope (ε n) L (x.1.2.1 i,x.2 i)
      ∂(physicalJoint hA laws ε T n : Measure (DrivenSample n))) / (n+3:ℕ) ≤
    ENNReal.ofReal (3*ε n) * (9 + ENNReal.ofReal (strongConstant hA * (1+Real.log (2+(L:ℝ)))^4)
      + (L*wienerCellConstant m)^(1/(m:ℝ))) := by
  let L := meshHorizon n (ε n) T
  let ν := chosenSite hA L
  have hs := chosenSite_spec hA L
  have hW : (∫⁻ v, driverCellMaximum L v.2 ∂(ν : Measure (Plane × WienerPath))) ≤
      (L*wienerCellConstant m)^(1/(m:ℝ)) := by
    have hh := wiener_max_cell_second_moment m hm L
    change (∫⁻ w, driverCellMaximum L w ∂(wienerLaw : Measure WienerPath)) ≤ _ at hh
    rw [← hs.2.1] at hh
    change (∫⁻ w, driverCellMaximum L w ∂(ν : Measure (Plane × WienerPath)).map Prod.snd) ≤ _ at hh
    rwa [lintegral_map (measurable_driverCellMaximum L) measurable_snd] at hh
  change (∑ i : Site n, ∫⁻ x, coupledAngleEnvelope (ε n) L (x.1.2.1 i,x.2 i)
    ∂(physicalJoint hA laws ε T n : Measure (DrivenSample n))) / (n+3:ℕ) ≤ _
  rw [lifted_average_site_cost ν (physicalJoint hA laws ε T n) (physicalJoint_fastDriver hA hl ε T n)
    (coupledAngleEnvelope (ε n) L) (measurable_coupledAngleEnvelope _ _)]
  simp only [coupledAngleEnvelope]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_right (fun v : Plane × WienerPath => 9 + gridSquared L v)
      (g := fun v : Plane × WienerPath => driverCellMaximum L v.2)
      ((measurable_driverCellMaximum L).comp measurable_snd),
    lintegral_add_right (fun _ : Plane × WienerPath => 9) (measurable_gridSquared L)]
  simp only [lintegral_const, measure_univ, mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hs.2.2) hW) (by positivity)

/-- Expected value of the measurable average itself, in the order used for Markov bounds. -/
theorem physicalJoint_lintegral_angle_cost (hA : oneSiteStrongApprox) {ω : ℝ} {laws : Laws}
    {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (ε : ℕ → ℝ)
    (T : ℝ) (n m : ℕ) (hm : 2 ≤ m) :
    let L := meshHorizon n (ε n) T
    (∫⁻ x, (∑ i : Site n, coupledAngleEnvelope (ε n) L (x.1.2.1 i,x.2 i)) / (n+3:ℕ)
      ∂(physicalJoint hA laws ε T n : Measure (DrivenSample n))) ≤
    ENNReal.ofReal (3*ε n) * (9 + ENNReal.ofReal (strongConstant hA * (1+Real.log (2+(L:ℝ)))^4)
      + (L*wienerCellConstant m)^(1/(m:ℝ))) := by
  let L := meshHorizon n (ε n) T
  let F (i : Site n) (x : DrivenSample n) := coupledAngleEnvelope (ε n) L (x.1.2.1 i,x.2 i)
  have hF (i : Site n) : Measurable (F i) := (measurable_coupledAngleEnvelope _ _).comp
    (((measurable_pi_apply i).comp measurable_fst.snd.fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  change (∫⁻ x, (∑ i, F i x) / (n+3:ℕ) ∂(physicalJoint hA laws ε T n : Measure (DrivenSample n))) ≤ _
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const _ (Finset.measurable_sum _ (fun i _ => hF i)),
    lintegral_finsetSum' Finset.univ (fun i _ => (hF i).aemeasurable)]
  exact physicalJoint_average_angle_cost hA hl ε T n m hm

end H2Path.Model
