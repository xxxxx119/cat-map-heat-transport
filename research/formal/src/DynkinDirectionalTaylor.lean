import DynkinElasticBudget
import DynkinSplitConvergence

noncomputable section
open Set

namespace H2Path.Model.ResearchQuestion

open private rotate_dist_le from DynkinSplitConvergence

/-- The linear combination of all commuting site generators for a single
deterministic vector of angular increments. -/
def directionalSpin {n} (ξ : Site n → ℝ) : State n →L[ℝ] State n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => (0,fun i d => ξ i * quarterTurn (x.2 i) d)
    map_add' := by intro x y; ext i d <;> fin_cases d <;> simp [quarterTurn] <;> ring
    map_smul' := by intro c x; ext i d <;> fin_cases d <;> simp [quarterTurn] <;> ring }

def directionPath {n} (ξ : Site n → ℝ) (x : State n) (v : ℝ) : State n :=
  rotateState (fun i => -(v * ξ i)) x

theorem directionPath_zero {n} (ξ : Site n → ℝ) (x : State n) : directionPath ξ x 0 = x := by
  ext i d <;> fin_cases d <;> simp [directionPath,rotateState,undoClockRotation]

theorem directionPath_hasDerivAt {n} (ξ : Site n → ℝ) (x : State n) (s : ℝ) :
    HasDerivAt (directionPath ξ x) (directionalSpin ξ (directionPath ξ x s)) s := by
  apply (hasDerivAt_const s x.1).prodMk
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro d
  have h : HasDerivAt (fun v : ℝ => -(v*ξ i)) (-(ξ i)) s := by
    simpa only [id,one_mul,Pi.neg_apply] using! ((hasDerivAt_id s).mul_const (ξ i)).neg
  fin_cases d
  · convert! (h.cos.mul_const (x.2 i 0)).sub (h.sin.mul_const (x.2 i 1)) using 1
    simp [directionPath,rotateState,undoClockRotation,quarterTurn]
    ring
  · convert! (h.sin.mul_const (x.2 i 0)).add (h.cos.mul_const (x.2 i 1)) using 1
    simp [directionPath,rotateState,undoClockRotation,quarterTurn]
    ring

private theorem directionalSpin_norm {n} (ξ : Site n → ℝ) (x : State n) :
    ‖directionalSpin ξ x‖ ≤ ‖ξ‖*‖x‖ := by
  change max ‖(0 : Field n)‖ ‖fun i d => ξ i*quarterTurn (x.2 i) d‖ ≤ _
  apply max_le (by simp; positivity)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro d
  have hp (j : Fin 2) : ‖x.2 i j‖ ≤ ‖x‖ :=
    (norm_le_pi_norm (x.2 i) j).trans ((norm_le_pi_norm x.2 i).trans (norm_snd_le x))
  change ‖ξ i * quarterTurn (x.2 i) d‖ ≤ _
  rw [norm_mul]
  apply mul_le_mul (norm_le_pi_norm ξ i) _ (norm_nonneg _) (norm_nonneg _)
  fin_cases d
  · simpa [quarterTurn] using hp 1
  · simpa [quarterTurn] using hp 0

private theorem directionPath_norm {n} (ξ : Site n → ℝ) (x : State n) (s : ℝ) :
    ‖directionPath ξ x s‖ ≤ 2 * ‖x‖ := by
  have H := rotate_dist_le (fun i => -(s*ξ i)) x 0
  have hz : rotateState (fun i => -(s*ξ i)) (0 : State n) = 0 := (rotationOperator _).map_zero
  simpa only [hz,dist_zero_right,directionPath] using H

def spinPower {n} (ξ : Site n → ℝ) (k : ℕ) (x : State n) : State n := (directionalSpin ξ ^ k) x

private theorem spinPower_bound {n} (ξ : Site n → ℝ) (x : State n) (k : ℕ) :
    ‖spinPower ξ k x‖ ≤ ‖ξ‖^k * ‖x‖ := by
  induction k with
  | zero => simp [spinPower]
  | succ k ih =>
    calc ‖spinPower ξ (k+1) x‖ = ‖directionalSpin ξ (spinPower ξ k x)‖ := by simp [spinPower,pow_succ']
         _ ≤ ‖ξ‖ * ‖spinPower ξ k x‖ := directionalSpin_norm _ _
         _ ≤ ‖ξ‖ * (‖ξ‖^k * ‖x‖) := mul_le_mul_of_nonneg_left ih (norm_nonneg _)
         _ = _ := by ring

/-- Mixed quadratic terms of the derivatives along the physical rotation. -/
def spinPair {n} (B : BilinearForm n) (ξ : Site n → ℝ) (i j : ℕ) (x : State n) : ℝ :=
  B (spinPower ξ i x) (spinPower ξ j x)

private theorem spinPair_hasDerivAt {n} (B : BilinearForm n) (ξ : Site n → ℝ)
    (x : State n) (s : ℝ) (i j : ℕ) :
    HasDerivAt (fun t => spinPair B ξ i j (directionPath ξ x t))
      (spinPair B ξ (i+1) j (directionPath ξ x s) + spinPair B ξ i (j+1) (directionPath ξ x s)) s := by
  have hy (k : ℕ) : HasDerivAt (fun t => spinPower ξ k (directionPath ξ x t))
      (spinPower ξ (k+1) (directionPath ξ x s)) s := by
    simpa only [spinPower,pow_succ,mul_apply_eq_comp,Function.comp_def] using!
      ((directionalSpin ξ ^ k).hasFDerivAt.comp_hasDerivAt s (directionPath_hasDerivAt ξ x s))
  exact (((boundedForm B).hasFDerivAt.comp_hasDerivAt s (hy i)).clm_apply (hy j))

def spinTaylorOne {n} (B : BilinearForm n) (ξ : Site n → ℝ) (x : State n) :=
  spinPair B ξ 0 1 x
def spinTaylorTwo {n} (B : BilinearForm n) (ξ : Site n → ℝ) (x : State n) :=
  spinPair B ξ 1 1 x + spinPair B ξ 0 2 x
def spinTaylorThree {n} (B : BilinearForm n) (ξ : Site n → ℝ) (x : State n) :=
  3 * spinPair B ξ 1 2 x + spinPair B ξ 0 3 x
def spinTaylorFour {n} (B : BilinearForm n) (ξ : Site n → ℝ) (x : State n) :=
  3 * spinPair B ξ 2 2 x + 4 * spinPair B ξ 1 3 x + spinPair B ξ 0 4 x

private theorem directionPath_derivatives {n} (B : BilinearForm n) (hs : ∀ x y, B x y = B y x)
    (ξ : Site n → ℝ) (x : State n) (s : ℝ) :
    let y := directionPath ξ x
    HasDerivAt (fun t => quadraticValue B (y t)) (spinTaylorOne B ξ (y s)) s ∧
    HasDerivAt (fun t => spinTaylorOne B ξ (y t)) (spinTaylorTwo B ξ (y s)) s ∧
    HasDerivAt (fun t => spinTaylorTwo B ξ (y t)) (spinTaylorThree B ξ (y s)) s ∧
    HasDerivAt (fun t => spinTaylorThree B ξ (y t)) (spinTaylorFour B ξ (y s)) s := by
  let y := directionPath ξ x
  let p := fun i j : ℕ => fun t : ℝ => spinPair B ξ i j (y t)
  have H (i j : ℕ) : HasDerivAt (p i j) (p (i+1) j s + p i (j+1) s) s := spinPair_hasDerivAt B ξ x s i j
  have sym (i j : ℕ) : p i j s = p j i s := hs _ _
  refine ⟨?_,H 0 1,?_,?_⟩
  · have h := (H 0 0).div_const (2 : ℝ)
    have eqf : (fun t => p 0 0 t / 2) = fun t => quadraticValue B (y t) := by
      funext t; simp [p,spinPower,spinPair,quadraticValue]
    change HasDerivAt (fun t => p 0 0 t / 2) ((p 1 0 s + p 0 1 s)/2) s at h
    rw [eqf,sym 1 0,add_self_div_two] at h
    exact h
  · convert! (H 1 1).add (H 0 2) using 1
    change 3*p 1 2 s + p 0 3 s = (p 2 1 s+p 1 2 s)+(p 1 2 s+p 0 3 s)
    rw [sym 2 1]; ring
  · convert! ((H 1 2).const_mul 3).add (H 0 3) using 1
    change 3*p 2 2 s + 4*p 1 3 s + p 0 4 s = 3*(p 2 2 s+p 1 3 s)+(p 1 3 s+p 0 4 s)
    ring

theorem spinPair_bound {n} (B : BilinearForm n) (ξ : Site n → ℝ)
    (x : State n) (i j : ℕ) :
    |spinPair B ξ i j x| ≤ ‖boundedForm B‖*‖ξ‖^(i+j)*‖x‖^2 := by
  let v := spinPower ξ i x
  let w := spinPower ξ j x
  calc
    |spinPair B ξ i j x| ≤ ‖boundedForm B v‖*‖w‖ := (boundedForm B v).le_opNorm _
    _ ≤ (‖boundedForm B‖*‖v‖)*‖w‖ := by gcongr; exact (boundedForm B).le_opNorm _
    _ ≤ (‖boundedForm B‖*(‖ξ‖^i * ‖x‖))*(‖ξ‖^j * ‖x‖) := by
      gcongr <;> apply spinPower_bound
    _ = _ := by rw [pow_add]; ring

private theorem fourth_bound {n} (B : BilinearForm n) (ξ : Site n → ℝ)
    (x : State n) (s : ℝ) : |spinTaylorFour B ξ (directionPath ξ x s)| ≤
    32 * ‖boundedForm B‖ * ‖x‖^2 * ‖ξ‖^4 := by
  let y := directionPath ξ x s
  let K := ‖boundedForm B‖ * ‖ξ‖^4 * ‖y‖^2
  have h (i j : ℕ) (hij : i+j=4) : |spinPair B ξ i j y| ≤ K := by
    simpa only [hij] using spinPair_bound B ξ y i j
  have h0 : |spinTaylorFour B ξ y| ≤ 8*K := by
    unfold spinTaylorFour
    calc
      _ ≤ (|3*spinPair B ξ 2 2 y| + |4*spinPair B ξ 1 3 y|) + |spinPair B ξ 0 4 y| :=
        (abs_add_le (3*spinPair B ξ 2 2 y+4*spinPair B ξ 1 3 y) (spinPair B ξ 0 4 y)).trans
          (add_le_add (abs_add_le (3*spinPair B ξ 2 2 y) (4*spinPair B ξ 1 3 y))
            (le_refl |spinPair B ξ 0 4 y|))
      _ ≤ _ := by rw [abs_mul,abs_mul]; norm_num; linarith [h 2 2 rfl,h 1 3 rfl,h 0 4 rfl]
  apply h0.trans
  have hy : ‖y‖^2 ≤ (2*‖x‖)^2 := by gcongr; exact directionPath_norm _ _ _
  calc 8*K ≤ 8*(‖boundedForm B‖*‖ξ‖^4*(2*‖x‖)^2) := by dsimp [K]; gcongr
       _ = _ := by ring

/-- Scalar Taylor formula up to degree three, using a polynomial based at the
variable centre. Its derivative contains exactly the fourth-derivative term. -/
private theorem taylor_three_bound (f a b c d : ℝ → ℝ) (K : ℝ)
    (ha : ∀ s, HasDerivAt f (a s) s) (hb : ∀ s, HasDerivAt a (b s) s)
    (hc : ∀ s, HasDerivAt b (c s) s) (hd : ∀ s, HasDerivAt c (d s) s)
    (hK : ∀ s ∈ Icc (0:ℝ) 1, |d s| ≤ K) :
    |f 1 - (f 0 + a 0 + b 0 / 2 + c 0 / 6)| ≤ K / 24 := by
  let P := fun s : ℝ => f s + (1-s)*a s + ((1-s)^2/2)*b s + ((1-s)^3/6)*c s
  have hP (s : ℝ) : HasDerivAt P (((1-s)^3/6)*d s) s := by
    have hlin := (hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s)
    convert! (((ha s).add (hlin.mul (hb s))).add (((hlin.pow 2).div_const 2).mul (hc s))).add
      (((hlin.pow 3).div_const 6).mul (hd s)) using 1
    dsimp; ring
  let D := fun s : ℝ => P s - P 0
  let bound := fun s : ℝ => (1-(1-s)^4)*K/24
  have dBound (s : ℝ) : HasDerivAt bound ((1-s)^3*K/6) s := by
    convert! (((hasDerivAt_const s (1:ℝ)).sub
      (((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s)).pow 4)).mul_const K).div_const 24 using 1
    dsimp; ring
  have ht := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := D) (B := bound) (a := 0) (b := 1)
    (fun s _ => ((hP s).sub_const (P 0)).continuousAt.continuousWithinAt)
    (fun s _ => ((hP s).sub_const (P 0)).hasDerivWithinAt)
    (by simp [D,bound]) dBound (fun s hs => by
      change |(1-s)^3/6*d s| ≤ (1-s)^3*K/6
      have hbase : 0 ≤ 1-s := sub_nonneg.mpr hs.2.le
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1-s)^3/6)]
      have H := hK s ⟨hs.1,hs.2.le⟩
      have hn : 0 ≤ (1-s)^3/6 := by positivity
      linarith only [mul_le_mul_of_nonneg_left H hn])
    (x := (1:ℝ)) ⟨zero_le_one,le_rfl⟩
  simpa [D,bound,P,Real.norm_eq_abs,div_mul_eq_mul_div] using ht

/-- Taylor expansion of the specified physical rotation in a deterministic
direction. The coefficient is coarse but independent of the direction. -/
theorem physical_quadratic_taylor_three {n} (B : BilinearForm n) (hs : ∀ x y, B x y = B y x)
    (ξ : Site n → ℝ) (x : State n) :
    |quadraticValue B (rotateState (fun i => -ξ i) x) -
      (quadraticValue B x + spinTaylorOne B ξ x + spinTaylorTwo B ξ x/2 + spinTaylorThree B ξ x/6)| ≤
       (32 * ‖boundedForm B‖ * ‖x‖^2 * ‖ξ‖^4)/24 := by
  let y := directionPath ξ x
  have H := taylor_three_bound (fun s => quadraticValue B (y s)) (fun s => spinTaylorOne B ξ (y s))
    (fun s => spinTaylorTwo B ξ (y s)) (fun s => spinTaylorThree B ξ (y s))
    (fun s => spinTaylorFour B ξ (y s)) _ (fun s => (directionPath_derivatives B hs ξ x s).1)
    (fun s => (directionPath_derivatives B hs ξ x s).2.1) (fun s => (directionPath_derivatives B hs ξ x s).2.2.1)
    (fun s => (directionPath_derivatives B hs ξ x s).2.2.2) (fun s _ => fourth_bound B ξ x s)
  simpa only [y,directionPath_zero,directionPath,one_mul] using H

theorem directionalSpin_sum {n} (ξ : Site n → ℝ) (x : State n) :
    directionalSpin ξ x = ∑ i, ξ i • siteRotation i x := by
  ext j d <;> fin_cases d <;>
    simp [directionalSpin,siteRotation,quarterTurn,Finset.sum_apply,Prod.fst_sum,Prod.snd_sum,
      Pi.single_apply,ite_apply,mul_ite]

theorem spinTaylorTwo_eq_sum {n} (B : BilinearForm n) (ξ : Site n → ℝ) (x : State n) :
    spinTaylorTwo B ξ x = ∑ i, ∑ j, (ξ i*ξ j)*
      (B (siteRotation i x) (siteRotation j x) + B x (siteRotation i (siteRotation j x))) := by
  change B (directionalSpin ξ x) (directionalSpin ξ x) +
    B x (directionalSpin ξ (directionalSpin ξ x)) = _
  have h2 : directionalSpin ξ (directionalSpin ξ x) =
      ∑ j, ∑ i, (ξ i * ξ j) • siteRotation i (siteRotation j x) := by
    conv_lhs => arg 2; rw [directionalSpin_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,directionalSpin_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul,mul_comm]
  rw [h2,Finset.sum_comm]
  simp only [directionalSpin_sum,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      Finset.mul_sum,mul_add,Finset.sum_add_distrib]
  ring_nf
  rw [add_comm]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem directionalSpin_neg {n} (ξ : Site n → ℝ) : directionalSpin (-ξ) = -directionalSpin ξ := by
  apply ContinuousLinearMap.ext
  intro x
  ext i d <;> simp [directionalSpin]

theorem spinTaylorOne_neg {n} (B : BilinearForm n) (ξ : Site n → ℝ) (x : State n) :
    spinTaylorOne B (-ξ) x = -spinTaylorOne B ξ x := by
  simp [spinTaylorOne,spinPair,spinPower,directionalSpin_neg]

theorem spinTaylorThree_neg {n} (B : BilinearForm n) (ξ : Site n → ℝ) (x : State n) :
    spinTaylorThree B (-ξ) x = -spinTaylorThree B ξ x := by
  simp [spinTaylorThree,spinPair,spinPower,directionalSpin_neg,pow_succ]; ring

private theorem continuous_spinPower {n} (x : State n) (k : ℕ) :
    Continuous (fun ξ : Site n → ℝ => spinPower ξ k x) := by
  induction k with
  | zero => simpa only [spinPower,pow_zero,one_apply_eq_self] using
      (continuous_const : Continuous (fun _ : Site n → ℝ => x))
  | succ k ih =>
    simp only [spinPower,pow_succ',mul_apply_eq_comp]
    change Continuous (fun ξ : Site n → ℝ => directionalSpin ξ (spinPower ξ k x))
    simp_rw [directionalSpin_sum]
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul ((continuous_siteRotation i).comp ih)

theorem continuous_spinPair {n} (B : BilinearForm n) (x : State n) (i j : ℕ) :
    Continuous (fun ξ => spinPair B ξ i j x) :=
  (continuous_bilinear_state B).comp ((continuous_spinPower x i).prodMk (continuous_spinPower x j))

theorem continuous_spinTaylorOne {n} (B : BilinearForm n) (x : State n) :
    Continuous (fun ξ => spinTaylorOne B ξ x) := continuous_spinPair B x 0 1

theorem continuous_spinTaylorTwo {n} (B : BilinearForm n) (x : State n) :
    Continuous (fun ξ => spinTaylorTwo B ξ x) :=
  (continuous_spinPair B x 1 1).add (continuous_spinPair B x 0 2)

theorem continuous_spinTaylorThree {n} (B : BilinearForm n) (x : State n) :
    Continuous (fun ξ => spinTaylorThree B ξ x) :=
  (continuous_const.mul (continuous_spinPair B x 1 2)).add (continuous_spinPair B x 0 3)

private theorem bound_by_four {r : ℝ} (hr : 0 ≤ r) (k : ℕ) (hk : k ≤ 4) : r^k ≤ 1+r^4 := by
  rcases le_total r 1 with h | h
  · exact (pow_le_one₀ hr h).trans (le_add_of_nonneg_right (by positivity))
  · exact (pow_le_pow_right₀ h hk).trans (le_add_of_nonneg_left zero_le_one)

theorem spinTaylorOne_growth {n} (B : BilinearForm n) (x : State n) :
    ∃ C : ℝ, ∀ ξ, ‖spinTaylorOne B ξ x‖ ≤ C*(1+‖ξ‖^4) := by
  refine ⟨‖boundedForm B‖*‖x‖^2,fun ξ => ?_⟩
  calc ‖spinTaylorOne B ξ x‖ ≤ ‖boundedForm B‖ * ‖ξ‖^(0+1:ℕ) * ‖x‖^2 := spinPair_bound B ξ x 0 1
       _ ≤ ‖boundedForm B‖*(1+‖ξ‖^4)*‖x‖^2 := by gcongr; exact bound_by_four (norm_nonneg _) _ (by decide)
       _ = _ := by ring

theorem spinTaylorThree_growth {n} (B : BilinearForm n) (x : State n) :
    ∃ C : ℝ, ∀ ξ, ‖spinTaylorThree B ξ x‖ ≤ C*(1+‖ξ‖^4) := by
  refine ⟨4*‖boundedForm B‖*‖x‖^2,fun ξ => ?_⟩
  have h (i j : ℕ) (hk : i+j ≤ 4) : |spinPair B ξ i j x| ≤ ‖boundedForm B‖*(1+‖ξ‖^4)*‖x‖^2 := by
    apply (spinPair_bound B ξ x i j).trans; gcongr; exact bound_by_four (norm_nonneg _) _ hk
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  linarith [h 1 2 (by decide),h 0 3 (by decide)]

end H2Path.Model.ResearchQuestion
