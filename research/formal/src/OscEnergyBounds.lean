import OscModes
import OscCurrent

noncomputable section
namespace H2Path.Model.ResearchQuestion

private def oscDensity {n} (ω : ℝ) (x : State n) (i : Site n) (d : Fin 2) : ℝ :=
  (x.2 i d)^2 + (oscBond x (prev i) d)^2 + (ω*x.1 i d)^2

private theorem oscDensity_sum {n} (ω : ℝ) (x : State n) (i : Site n) :
    ∑ d, oscDensity ω x i d = 2*energyAt ω x i := by
  simp [oscDensity,oscBond,energyAt,next_prev,Fin.sum_univ_two]
  ring

private theorem osc_scalar_corrector (p q b u v w : ℝ) :
    |2*b*(p+q)+(1/4:ℝ)*b^2| ≤ 3*(q^2+u^2+v^2+(p^2+b^2+w^2)) := by
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (b+p),sq_nonneg (b-p),sq_nonneg (b+q),sq_nonneg (b-q),
    sq_nonneg b,sq_nonneg p,sq_nonneg q,sq_nonneg u,sq_nonneg v,sq_nonneg w]

private theorem osc_scalar_u (p q b u v w : ℝ) :
    |q^2-v^2+b*u| ≤ 3*(q^2+u^2+v^2+(p^2+b^2+w^2)) := by
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (b+u),sq_nonneg (b-u),
    sq_nonneg b,sq_nonneg p,sq_nonneg q,sq_nonneg u,sq_nonneg v,sq_nonneg w]

private theorem osc_local_sum_bound {n} (ω : ℝ) (x : State n) (i : Site n) (f : Fin 2 → ℝ)
    (hf : ∀ d, |f d| ≤ 3*(oscDensity ω x i d+oscDensity ω x (next i) d)) :
    |∑ d, f d| ≤ 6*(energyAt ω x i + energyAt ω x (next i)) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ d, 3*(oscDensity ω x i d+oscDensity ω x (next i) d) := Finset.sum_le_sum fun d _ => hf d
    _ = _ := by rw [← Finset.mul_sum,Finset.sum_add_distrib,oscDensity_sum,oscDensity_sum]; ring

theorem osc_local_corrector_bound {n} (ω : ℝ) (x : State n) (i : Site n) :
    |quadraticValue (oscLocalCorrector i) x| ≤ 6*(energyAt ω x i + energyAt ω x (next i)) := by
  rw [oscLocalCorrector_value]
  apply osc_local_sum_bound
  intro d
  simp only [oscDensity,prev_next]
  exact osc_scalar_corrector _ _ _ _ _ _

theorem osc_local_u_bound {n} (ω : ℝ) (x : State n) (i : Site n) :
    |oscLocalU ω x i| ≤ 6*(energyAt ω x i + energyAt ω x (next i)) := by
  unfold oscLocalU
  apply osc_local_sum_bound
  intro d
  simp only [oscDensity,prev_next,mul_pow]
  simpa only [mul_pow] using osc_scalar_u (x.2 (next i) d) (x.2 i d) (oscBond x i d) (oscBond x (prev i) d)
    (ω*x.1 i d) (ω*x.1 (next i) d)

private theorem osc_weighted_energy_bound {n} (ω : ℝ) (x : State n) (a f : Site n → ℝ) {L : ℝ}
    (hL : 0 ≤ L) (ha : ∀ i, |a i| ≤ L)
    (hf : ∀ i, |f i| ≤ 6*(energyAt ω x i + energyAt ω x (next i))) :
    |∑ i, a i*f i| ≤ 12*L*totalEnergy ω x := by
  have shift := Equiv.sum_comp (⟨next,prev,prev_next,next_prev⟩ : Site n ≃ Site n) (energyAt ω x)
  change ∑ i, energyAt ω x (next i) = ∑ i, energyAt ω x i at shift
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, L*(6*(energyAt ω x i + energyAt ω x (next i))) := by
      apply Finset.sum_le_sum; intro i _; rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (ha i) (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left (hf i) hL)
    _ = _ := by rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib,shift,totalEnergy]; ring

theorem osc_corrector_bound {n} (ω : ℝ) (j : ℕ) (x : State n) :
    |quadraticValue (oscCorrector (oscModeWeight n j)) x| ≤ 12 * |waveNumber j| * totalEnergy ω x := by
  unfold oscCorrector
  rw [← heatFormSum_value]
  exact osc_weighted_energy_bound ω x _ _ (abs_nonneg _) (oscModeWeight_abs_le n j) (osc_local_corrector_bound ω x)

theorem osc_u_bound {n} (ω : ℝ) (j : ℕ) (x : State n) :
    |oscWeightedU ω (oscModeWeight n j) x| ≤ 12*((waveNumber j)^2/size n)*totalEnergy ω x := by
  let a := oscModeWeight n j
  let u := oscLocalU ω x
  have shift := Equiv.sum_comp (⟨prev,next,next_prev,prev_next⟩ : Site n ≃ Site n)
    (fun i => a i * u (next i))
  change (∑ i, a (prev i)*u (next (prev i))) = ∑ i, a i*u (next i) at shift
  simp only [next_prev] at shift
  have split : oscWeightedU ω a x = ∑ i, (a (prev i)-a i)*u i := by
    change ∑ i, a i*(u (next i)-u i) = _
    simp only [mul_sub,sub_mul,Finset.sum_sub_distrib,shift]
  rw [split]
  have hp : 0 < size n := by unfold size; positivity
  apply osc_weighted_energy_bound ω x _ _ (div_nonneg (sq_nonneg _) hp.le) _ (osc_local_u_bound ω x)
  intro i
  rw [abs_sub_comm]
  exact oscModeWeight_delta n j i

end H2Path.Model.ResearchQuestion
