import HeatFourthMoment
import H2Analysis.Matrix

noncomputable section
open MeasureTheory Matrix
namespace H2Path.Model.ResearchQuestion
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Each entry is counted once, in a selected row or in the remaining
part of a selected column. -/
private theorem row_column_split (S : Finset ι) (A : ι → ι → ℝ)
    (ha : ∀ i ∉ S, ∀ j ∉ S, A i j = 0) :
    ∑ i, ∑ j,A i j =
      ∑ i ∈ S, ((∑ j,A i j) + ∑ j, if j ∈ S then 0 else A j i) := by
  classical
  rw [Finset.sum_add_distrib,←S.sum_add_sum_compl (fun i => ∑ j,A i j)]
  congr 1
  have hrow (i : ι) (hi : i ∈ Sᶜ) : ∑ j,A i j = ∑ j ∈ S,A i j := by
    apply (Finset.sum_subset (Finset.subset_univ S) ?_).symm
    exact fun j _ hj => ha _ (Finset.mem_compl.mp hi) _ hj
  rw [Finset.sum_congr rfl hrow,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  symm
  rw [←S.sum_add_sum_compl (fun j => if j ∈ S then 0 else A j i)]
  simp only [Finset.sum_ite_of_true (s := S) (fun j hj => hj),Finset.sum_const_zero,zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  simp [Finset.mem_compl.mp hj]

private def outsideColumn (S : Finset ι) (C : SqMat ι) (k : ι) (j : ι) : ℝ :=
  if j ∈ S then 0 else C j k

/-- A matrix supported on two rows and two columns is a sum of four
products of linear probes. The resulting bound uses exactly its HS norm. -/
theorem two_row_column_fourth_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ι → ℝ) (K : ℝ) (S : Finset ι) (hcard : S.card ≤ 2) (C : SqMat ι)
    (hC : ∀ i ∉ S, ∀ j ∉ S, C i j = 0)
    (hm : ∀ (k : ι) (a : ι → ℝ),
      Integrable (fun v => (X v k * (a ⬝ᵥ X v))^2) μ ∧
      (∫ v, (X v k * (a ⬝ᵥ X v))^2 ∂μ) ≤ K*(∑ j,(a j)^2)) :
    (∫ v, (X v ⬝ᵥ (C.mulVec (X v)))^2 ∂μ) ≤ 4*K*hs C C := by
  classical
  let D := outsideColumn S C
  let f := fun (k : ι) v => X v k*(C k ⬝ᵥ X v)
  let g := fun (k : ι) v => X v k*(D k ⬝ᵥ X v)
  have decomp (v : Ω) : X v ⬝ᵥ (C.mulVec (X v)) = ∑ k ∈ S,(f k v+g k v) := by
    let A := fun i j => X v i*(C i j*X v j)
    have hz : ∀ i ∉ S, ∀ j ∉ S,A i j = 0 := by intro i hi j hj; simp [A,hC i hi j hj]
    change (∑ i, X v i*(∑ j, C i j*X v j)) = _
    simp only [Finset.mul_sum]
    rw [row_column_split S A hz]
    apply Finset.sum_congr rfl
    intro k _
    change _ = X v k*(∑ j,C k j*X v j) + X v k*(∑ j,D k j*X v j)
    simp only [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ S <;> simp [D,outsideColumn,A,hj]
    ring
  have hs_norm : ∑ i ∈ S, ((∑ j,(C i j)^2) + ∑ j,(D i j)^2) = hs C C := by
    change _ = ∑ j, ∑ i,C i j * C i j
    rw [Finset.sum_comm (f := fun j i => C i j*C i j)]
    have H := row_column_split S (fun i j => (C i j)^2)
      (fun i hi j hj => by simp [hC i hi j hj])
    simp_rw [←sq] 
    rw [H]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ S <;> simp [D,outsideColumn,hj]
  let w := fun k v => (f k v)^2+(g k v)^2
  have wi k : Integrable (w k) μ := ((hm k (C k)).1).add ((hm k (D k)).1)
  have we k : (∫ v,w k v ∂μ) ≤ K*((∑ j,(C k j)^2)+∑ j,(D k j)^2) := by
    change (∫ v,(f k v)^2+(g k v)^2 ∂μ) ≤ _
    have hf : Integrable (fun v => (f k v)^2) μ := (hm k (C k)).1
    have hg : Integrable (fun v => (g k v)^2) μ := (hm k (D k)).1
    rw [integral_add hf hg,mul_add]
    exact add_le_add (hm k (C k)).2 (hm k (D k)).2
  have hu (v : Ω) : (X v ⬝ᵥ (C.mulVec (X v)))^2 ≤ 4*∑ k ∈ S, w k v := by
    rw [decomp]
    calc
      _ ≤ (S.card:ℝ)*∑ k ∈ S,(f k v+g k v)^2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun k => f k v+g k v)
      _ ≤ 2*∑ k ∈ S,(f k v+g k v)^2 := by gcongr; exact_mod_cast hcard
      _ ≤ 2*∑ k ∈ S,2*w k v := by
        gcongr with k
        dsimp [w]
        nlinarith [sq_nonneg (f k v-g k v)]
      _ = _ := by rw [← Finset.mul_sum]; ring
  calc
    _ ≤ ∫ v,4*∑ k ∈ S, w k v ∂μ := integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      ((integrable_finsetSum _ fun k _ => wi k).const_mul _) (ae_of_all _ hu)
    _ = 4*∑ k ∈ S, ∫ v,w k v ∂μ := by rw [integral_const_mul,integral_finsetSum _ (fun k _ => wi k)]
    _ ≤ 4*∑ k ∈ S,K*((∑ j,(C k j)^2)+∑ j,(D k j)^2) := by gcongr with k; apply we
    _ = _ := by rw [←Finset.mul_sum,hs_norm]; ring

omit [DecidableEq ι] in
theorem site_commutator_support (S : Finset ι) (B J : SqMat ι)
    (hrow : ∀ i ∉ S, ∀ j, J i j = 0) (hcol : ∀ j ∉ S, ∀ i, J i j = 0)
    (i : ι) (hi : i ∉ S) (j : ι) (hj : j ∉ S) : bracket B J i j = 0 := by
  simp [bracket,Matrix.sub_apply,Matrix.mul_apply,hrow i hi,hcol j hj]

/-- Transfer the two-row/two-column estimate to the actual Wiener-driven
reference. The ambient Euclidean coordinate map can be a redundant isometry. -/
theorem physical_strip_matrix_fourth {n} {ω K : ℝ} (hω : 0 < ω) {laws : Laws}
    {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (hK : dualFourthBound ω laws K)
    (ε : ℝ) {τ r : ℝ} (hτ : 0 ≤ τ) (hr : r ∈ Set.Icc 0 τ)
    (E : State n →ₗ[ℝ] (ι → ℝ)) (hE : ∀ z, (∑ j, (E z j)^2) = 2*totalEnergy ω z)
    (S : Finset ι) (hcard : S.card ≤ 2) (C : SqMat ι)
    (hC : ∀ i ∉ S, ∀ j ∉ S, C i j = 0) :
    let X := fun p : State n × WienerField n => E (drivenPath ω ε p.1 τ hτ r p.2)
    (∫ v, (X v ⬝ᵥ (C.mulVec (X v)))^2 ∂(slowLaw laws n).prod (siteWienerLaw n)) ≤ 4*K*hs C C := by
  intro X
  apply two_row_column_fourth_bound _ X K S hcard C hC
  intro k a
  let L (j : ι) := (LinearMap.proj j : (ι → ℝ) →ₗ[ℝ] ℝ).comp E
  let R := ∑ j, a j • L j
  have hL (z : State n) : (L k z)^2 ≤ 2*totalEnergy ω z := by
    rw [←hE]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (E z j)) (Finset.mem_univ k)
  have eval (z) : R z = a ⬝ᵥ E z := by simp [R,L,dotProduct,LinearMap.sum_apply,smul_eq_mul]
  have hR (z : State n) : (R z)^2 ≤ (∑ j, (a j)^2)*(2*totalEnergy ω z) := by
    rw [eval,←hE]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  obtain ⟨hi,he⟩ := drivenPath_mixed_probe hω hl hK ε hτ hr (L k) R hL
    (Finset.sum_nonneg (fun j _ => sq_nonneg (a j))) hR
  simp only [eval] at hi he
  exact ⟨hi,he⟩

end H2Path.Model.ResearchQuestion
