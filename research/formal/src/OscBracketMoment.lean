import HeatCoordinateMoment
import HeatWeightedSlowCost
import ProductConditionalSquare
import ConditionalCalibration

noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace H2Path.Model.ResearchQuestion

/-- Six energy coordinates and the propagated directional fourth moment give a
constant independent of site, window length, noise scale and system size. -/
theorem osc_site_energy_second {n} {ω K : ℝ} (hω : 0 < ω) {laws : Laws}
    {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (hK : dualFourthBound ω laws K)
    (ε : ℝ) {τ r : ℝ} (hτ : 0 ≤ τ) (hr : r ∈ Icc 0 τ) (i : Site n) :
    let μ := (slowLaw laws n).prod (siteWienerLaw n)
    let f := fun p : State n × WienerField n => (energyAt ω (drivenPath ω ε p.1 τ hτ r p.2) i)^2
    Integrable f μ ∧ (∫ p,f p ∂μ) ≤ 9*K := by
  let Z := fun p : State n × WienerField n => drivenPath ω ε p.1 τ hτ r p.2
  let μ := (slowLaw laws n).prod (siteWienerLaw n)
  let L (d : Fin 6) := (LinearMap.proj (i,d) : (HeatIndex n → ℝ) →ₗ[ℝ] ℝ).comp (heatCoords ω)
  have hb (d : Fin 6) (z : State n) : (L d z)^2 ≤ 2*totalEnergy ω z := by
    rw [←heatCoords_squared_norm ω]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (heatCoords ω z j)) (Finset.mem_univ (i,d))
  have H (d) := drivenPath_linear_fourth hω hl hK ε hτ hr (L d) (hb d)
  let q (d : Fin 6) (p : State n × WienerField n) := (L d (Z p))^4
  have hi (d) : Integrable (q d) μ := (H d).1
  have he (d) : (∫ p,q d p ∂μ) ≤ K := (H d).2
  have hc : Continuous (fun z : State n => (energyAt ω z i)^2) := by unfold energyAt; fun_prop
  have henergy := integrable_slow_stateObservable hω hl ε hc hτ hr
  refine ⟨henergy,?_⟩
  change (∫ p,(energyAt ω (Z p) i)^2 ∂μ) ≤ 9*K
  have ht (p : State n × WienerField n) : (energyAt ω (Z p) i)^2 ≤ (6/4 : ℝ)*∑ d,q d p := by
    let a := fun d : Fin 6 => L d (Z p)
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 6 => (1:ℝ)) (fun d => (a d)^2)
    have H₀ : (∑ d : Fin 6, (a d)^2) = 2*energyAt ω (Z p) i := heatCoordinates_energyAt ω (Z p) i
    have eq (d) : ((a d)^2)^2 = q d p := by dsimp [q,a]; ring
    simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_ofNat,mul_one,eq,H₀] at h
    nlinarith only [h]
  calc
    _ ≤ ∫ p,(6/4 : ℝ)*∑ d,q d p ∂μ := integral_mono henergy
      ((integrable_finsetSum _ (fun d _ => hi d)).const_mul _) ht
    _ = (6/4 : ℝ)*∑ d,∫ p,q d p ∂μ := by rw [integral_const_mul,integral_finsetSum _ (fun d _ => hi d)]
    _ ≤ (6/4 : ℝ)*∑ _ : Fin 6, K := by gcongr with d; exact he d
    _ = _ := by simp; ring

/-- The conditional square formula at the left endpoint gives the Wiener
cost of this same forward martingale on its original horizon. -/
theorem osc_slow_second_moment {n} {ω ε : ℝ} (hω : 0 < ω) {laws : Laws}
    {ρ : ProbabilityMeasure ℝ} (hl : legalInitial ω laws ρ) (he : 0 < ε)
    (B : BilinearForm n) (hB : ∀ x y, B x y = B y x)
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : t ∈ Icc 0 τ) :
    let μ := (slowLaw laws n).prod (siteWienerLaw n)
    let M := fun p : State n × WienerField n => (referenceMartingaleProcess ω ε p.1 B τ hτ t p.2)^2
    Integrable M μ ∧ (∫ p,M p ∂μ) = ∫ r in Icc 0 t, ∫ p : State n × WienerField n,
        quadraticBracket B B (drivenPath ω ε p.1 τ hτ r p.2) ∂μ := by
  let μ := (slowLaw laws n).prod (siteWienerLaw n)
  let e : ℝ≥0 := ⟨ε,he.le⟩
  let m := jointPhysicalFiltration n e 0
  let G := quadraticBracket B B
  let M := fun p : State n × WienerField n => (referenceMartingaleProcess ω ε p.1 B τ hτ t p.2)^2
  let A := fun p : State n × WienerField n => pathWindowIntegral ω ε p.1 G τ hτ 0 t p.2
  have hf := continuous_quadraticBracket B B
  obtain ⟨hI,hA,hE⟩ := slowLaw_conditional_square_increment hω hl (e:=e) (show 0 < e from he)
    B hB hτ le_rfl ht.1 ht.2
  simp only [referenceSquareIncrement,referenceMartingaleProcess_zero_time,sub_zero] at hI hE
  change Integrable M μ at hI
  change Integrable A μ at hA
  change μ[M|m] =ᵐ[μ] μ[A|m] at hE
  refine ⟨hI,?_⟩
  change (∫ p,M p ∂μ) = _
  calc
    _ = ∫ p,A p ∂μ := by
      rw [←integral_condExp (f:=M) ((jointPhysicalFiltration n e).le 0),
        ←integral_condExp (f:=A) ((jointPhysicalFiltration n e).le 0)]
      exact integral_congr_ae hE
    _ = ∫ z, ∫ b, A (z,b) ∂siteWienerLaw n ∂slowLaw laws n := integral_prod _ hA
    _ = ∫ z, ∫ r in Icc 0 t, ∫ b,G (drivenPath ω ε z τ hτ r b) ∂siteWienerLaw n ∂volume ∂slowLaw laws n := by
      apply integral_congr_ae (ae_of_all _ ?_)
      exact fun z => integral_pathWindowIntegral hω ε z hf hτ le_rfl ht.2
    _ = _ := slow_energy_window_fubini hω hl ε (fun _ => G)
      (hf.comp continuous_snd) hτ ht

end H2Path.Model.ResearchQuestion
