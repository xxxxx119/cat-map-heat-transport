import MeanLocalGenerator
import MeanPairBounds

noncomputable section
namespace H2Path.Model.ResearchQuestion

private theorem mv_add {n} (a f g : Site n → ℝ) :
    meanSiteSum a (fun i => f i+g i) = meanSiteSum a f + meanSiteSum a g := by
  simp only [meanSiteSum,mul_add,Finset.sum_add_distrib,add_div]

private theorem mv_sub {n} (a f g : Site n → ℝ) :
    meanSiteSum a (fun i => f i-g i) = meanSiteSum a f - meanSiteSum a g := by
  simp only [meanSiteSum,mul_sub,Finset.sum_sub_distrib,sub_div]

private theorem mv_smul {n} (a f : Site n → ℝ) (c : ℝ) :
    meanSiteSum a (fun i => c*f i) = c*meanSiteSum a f := by
  simp only [meanSiteSum,mul_left_comm (a _) c,← Finset.mul_sum,mul_div_assoc]

private theorem mv_weight_sub {n} (a b f : Site n → ℝ) :
    meanSiteSum (fun i => a i-b i) f = meanSiteSum a f - meanSiteSum b f := by
  simp only [meanSiteSum,sub_mul,Finset.sum_sub_distrib,sub_div]

private theorem mv_prev {n} (a f : Site n → ℝ) :
    meanSiteSum a (fun i => f (prev i)) = meanSiteSum (fun i => a (next i)) f := by
  have h := Equiv.sum_comp (meanNext (n:=n)).symm (fun i => a (next i)*f i)
  change (∑ i, a (next (prev i))*f (prev i)) = _ at h
  simpa only [meanSiteSum,next_prev] using congrArg (fun c : ℝ => c / size n) h

private theorem mv_next {n} (a f : Site n → ℝ) :
    meanSiteSum a (fun i => f (next i)) = meanSiteSum (fun i => a (prev i)) f := by
  have h := Equiv.sum_comp (meanNext (n:=n)) (fun i => a (prev i)*f i)
  change (∑ i, a (prev (next i))*f (next i)) = _ at h
  simpa only [meanSiteSum,prev_next] using congrArg (fun c : ℝ => c / size n) h

theorem mean_perm_prev {n} (σ : Equiv.Perm (Site n)) (hσ : ∀ i, σ (next i) = next (σ i))
    (i : Site n) : σ (prev i) = prev (σ i) := by
  have h := congrArg prev (hσ (prev i))
  simpa only [next_prev,prev_next] using h.symm

theorem meanVirial_generator {n} (ω : ℝ) (a : Site n → ℝ) (σ : Equiv.Perm (Site n))
    (hσ : ∀ i, σ (next i) = next (σ i)) (x : State n) :
    quadraticGenerator ω (meanVirial a σ) x -
      (meanPP a σ x + meanQQ a (σ.trans meanNext) x + meanQQ a (σ.trans meanNext.symm) x -
      (2+ω^2)*meanQQ a σ x) =
    (meanQQ (fun i => a (next i)-a i) (σ.trans meanNext) x +
     meanQQ (fun i => a (prev i)-a i) (σ.trans meanNext.symm) x)/2 := by
  let q (i k : Site n) := ∑ d : Fin 2, x.1 i d*x.1 k d
  let pp (i : Site n) := ∑ d : Fin 2, x.2 i d*x.2 (σ i) d
  let qp (i : Site n) := q i (next (σ i))
  let qm (i : Site n) := q i (prev (σ i))
  let q0 (i : Site n) := q i (σ i)
  have localEq (i : Site n) : quadraticGenerator ω (meanVirialLocal i (σ i)) x =
      pp i + (1/2:ℝ)*(qm (next i)+qp (prev i)+qp i+qm i) - (2+ω^2)*q0 i := by
    rw [meanVirialLocal_generator]
    simp only [qp,qm,q0,q,pp,hσ,mean_perm_prev σ hσ,prev_next,next_prev,elasticForce,Fin.sum_univ_two]
    ring
  rw [meanVirial,meanForm_gen]
  simp_rw [localEq]
  change meanSiteSum a (fun i => pp i + (1/2:ℝ)*(qm (next i)+qp (prev i)+qp i+qm i) - (2+ω^2)*q0 i) -
    (meanSiteSum a pp + meanSiteSum a qp + meanSiteSum a qm - (2+ω^2)*meanSiteSum a q0) =
    (meanSiteSum (fun i => a (next i)-a i) qp + meanSiteSum (fun i => a (prev i)-a i) qm)/2
  simp only [mv_sub,mv_add,mv_smul,mv_next,mv_prev,mv_weight_sub]
  ring

def meanOutgoing {n} (q : Field n) : Field n := fun i => meanBond q (next i)

theorem meanCrossEnergy_generator {n} (ω : ℝ) (a : Site n → ℝ) (σ : Equiv.Perm (Site n))
    (hσ : ∀ i, σ (next i) = next (σ i)) (hne : ∀ i, σ i ≠ i) (x : State n) :
    quadraticGenerator ω (meanCrossEnergy ω a σ) x + (1/4:ℝ)*meanPP a σ x =
    -(meanPair (fun i => a (next i)-a i) σ x.2 (meanOutgoing x.1) +
      meanPair (fun i => a (next i)-a i) σ (meanOutgoing x.1) x.2)/2 := by
  let flux (i : Site n) := meanCrossFlux x i (σ i)
  let pp (i : Site n) := ∑ d : Fin 2, x.2 i d*x.2 (σ i) d
  have cell (i : Site n) : quadraticGenerator ω (meanCrossEnergyLocal ω i (σ i)) x =
      flux (prev i) - flux i - (1/4:ℝ)*pp i := by
    simpa only [flux,pp,mean_perm_prev σ hσ] using meanCrossEnergyLocal_generator ω i (σ i) (hne i) x
  have exactFlux : quadraticGenerator ω (meanCrossEnergy ω a σ) x + (1/4:ℝ)*meanPP a σ x =
      meanSiteSum (fun i => a (next i)-a i) flux := by
    rw [meanCrossEnergy,meanForm_gen]
    simp_rw [cell]
    change meanSiteSum a (fun i => flux (prev i)-flux i-(1/4:ℝ)*pp i) + (1/4:ℝ)*meanSiteSum a pp = _
    simp only [mv_sub,mv_smul,mv_prev,mv_weight_sub]; ring
  rw [exactFlux]
  let g (i : Site n) := ∑ d : Fin 2, x.2 i d*meanOutgoing x.1 (σ i) d
  let h (i : Site n) := ∑ d : Fin 2, meanOutgoing x.1 i d*x.2 (σ i) d
  have pairEq (i : Site n) : flux i = (-1/2:ℝ)*(g i + h i) := by
    simp only [flux,meanCrossFlux,g,h,meanOutgoing,meanBond,oscBond,prev_next,Fin.sum_univ_two]; ring
  change meanSiteSum _ flux = -(meanSiteSum _ g + meanSiteSum _ h)/2
  simp_rw [show flux = fun i => (-1/2:ℝ)*(g i+h i) from funext pairEq]
  rw [mv_smul,mv_add]; ring

end H2Path.Model.ResearchQuestion
