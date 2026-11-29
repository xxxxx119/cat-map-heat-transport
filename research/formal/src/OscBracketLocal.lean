import OscCurrent
import OscBracketMoment

noncomputable section
open Set MeasureTheory
namespace H2Path.Model.ResearchQuestion

/-- Signed rotation derivative of the weighted corrector in the convention of
the actual physical site rotation. Only the two bonds incident to the site enter. -/
theorem oscCorrector_site_derivative {n} (a : Site n → ℝ) (x : State n) (i : Site n) :
    oscCorrector a x (siteRotation i x) = 2 * ∑ d : Fin 2,
      (a i*oscBond x i d + a (prev i)*oscBond x (prev i) d)*quarterTurn (x.2 i) d := by
  classical
  let g (j : Site n) := 2 * ∑ d, oscBond x j d*quarterTurn (x.2 i) d
  have hp (j : Site n) (d : Fin 2) : (siteRotation i x).2 j d =
      if j=i then quarterTurn (x.2 i) d else 0 := by
    by_cases h : j=i <;> simp [siteRotation,h,Pi.single_eq_of_ne]
  have hr (j : Site n) (d : Fin 2) : oscBond (siteRotation i x) j d = 0 := by
    simp [oscBond,siteRotation]
  have hn (j : Site n) : next j=i ↔ j=prev i := by
    constructor
    · intro h; rw [←h,prev_next]
    · rintro rfl; exact next_prev _
  have hloc (j : Site n) : oscLocalCorrector j x (siteRotation i x) =
      (if j=prev i then g j else 0) + (if j=i then g j else 0) := by
    simp only [oscLocalCorrector_apply,hr,hp,hn,zero_mul,mul_zero,add_zero,g,Fin.sum_univ_two]
    split_ifs <;> ring
  simp only [oscCorrector,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,hloc,
    mul_add,mul_ite,mul_zero,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [g,Fin.sum_univ_two]
  ring

private theorem osc_coord_energy {n} (ω : ℝ) (x : State n) (i : Site n) (d : Fin 2) :
    (x.2 i d)^2 ≤ 2*energyAt ω x i ∧
    (oscBond x (prev i) d)^2 ≤ 2*energyAt ω x i := by
  have H := Finset.single_le_sum (f := fun d : Fin 2 =>
    (x.2 i d)^2 + (x.1 i d-x.1 (prev i) d)^2 + ω^2*(x.1 i d)^2)
    (fun j _ => by positivity) (Finset.mem_univ d)
  simp only [oscBond,next_prev,energyAt]
  constructor <;> nlinarith [sq_nonneg (x.2 i d),sq_nonneg (x.1 i d-x.1 (prev i) d),
    mul_nonneg (sq_nonneg ω) (sq_nonneg (x.1 i d))]

private theorem osc_turn_component_bound {n} (ω : ℝ) (x : State n) (i : Site n) (d : Fin 2) :
    (quarterTurn (x.2 i) d)^2 ≤ 2*energyAt ω x i := by
  fin_cases d
  · simpa [quarterTurn] using (osc_coord_energy ω x i 1).1
  · simpa [quarterTurn] using (osc_coord_energy ω x i 0).1

theorem oscCorrector_square_local {n} (ω : ℝ) (a : Site n → ℝ) {W : ℝ} (hW : 0 ≤ W)
    (ha : ∀ j, |a j| ≤ W) (x : State n) (i : Site n) :
    (oscCorrector a x (siteRotation i x))^2 ≤
      64*W^2*((energyAt ω x (next i))^2 + 3*(energyAt ω x i)^2) := by
  let e := energyAt ω x
  let P (d : Fin 2) := quarterTurn (x.2 i) d
  let F (d : Fin 2) := (a i*oscBond x i d+a (prev i)*oscBond x (prev i) d)*P d
  have e0 (j : Site n) : 0 ≤ e j := by dsimp [e,energyAt]; positivity
  have b (j : Site n) (d : Fin 2) : |a j*oscBond x j d*P d| ≤ W*(e (next j)+e i) := by
    have hbond : (oscBond x j d)^2 ≤ 2*e (next j) := by
      simpa only [prev_next,e] using (osc_coord_energy ω x (next j) d).2
    have hp : (P d)^2 ≤ 2*e i := osc_turn_component_bound ω x i d
    have hc : |oscBond x j d*P d| ≤ e (next j)+e i := by
      rw [abs_le]
      constructor <;> nlinarith only [hbond,hp,sq_nonneg (oscBond x j d+P d),sq_nonneg (oscBond x j d-P d)]
    rw [mul_assoc,abs_mul]
    exact mul_le_mul (ha j) hc (abs_nonneg _) hW
  have dBound (d : Fin 2) : |F d| ≤ W*(e (next i)+3*e i) := by
    dsimp only [F]
    rw [add_mul]
    have H := (abs_add_le ..).trans (add_le_add (b i d) (b (prev i) d))
    rw [next_prev] at H
    exact H.trans_eq (by ring)
  have h : |oscCorrector a x (siteRotation i x)| ≤ 4*W*(e (next i)+3*e i) := by
    rw [oscCorrector_site_derivative]
    change |2*∑ d,F d| ≤ _
    rw [Fin.sum_univ_two,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have H := (abs_add_le ..).trans (add_le_add (dBound 0) (dBound 1))
    linarith only [H]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hsq
  have hh : (e (next i)+3*e i)^2 ≤ 4*((e (next i))^2+3*(e i)^2) := by
    nlinarith [sq_nonneg (e (next i)-e i)]
  exact hsq.trans (by nlinarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) (sq_nonneg W))])

theorem oscCorrector_bracket_local {n} (ω : ℝ) (a : Site n → ℝ) {W : ℝ} (hW : 0 ≤ W)
    (ha : ∀ i, |a i| ≤ W) (x : State n) :
    quadraticBracket (oscCorrector a) (oscCorrector a) x ≤
      128*W^2*∑ i,(energyAt ω x i)^2 := by
  let e := fun i => (energyAt ω x i)^2
  let perm : Site n ≃ Site n := ⟨next,prev,prev_next,next_prev⟩
  have shift : (∑ i,e (next i)) = ∑ i,e i := Equiv.sum_comp perm e
  rw [quadraticBracket_self]
  calc
    _ ≤ (1/2:ℝ)*∑ i,64*W^2*(e (next i)+3*e i) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => oscCorrector_square_local ω a hW ha x i)) (by norm_num)
    _ = _ := by rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,shift]; dsimp [e]; ring

end H2Path.Model.ResearchQuestion
