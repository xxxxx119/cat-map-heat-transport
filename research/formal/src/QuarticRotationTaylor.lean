import DynkinSpinMoments

noncomputable section
open Set MeasureTheory ProbabilityTheory
namespace H2Path.Model.ResearchQuestion
open private directionPath_derivatives directionPath_norm taylor_three_bound from DynkinDirectionalTaylor

def quadraticSpinJet {n} (B : BilinearForm n) (u : Site n → ℝ) (x : State n) : ℕ → ℝ
  | 0 => quadraticValue B x
  | 1 => spinTaylorOne B u x
  | 2 => spinTaylorTwo B u x
  | 3 => spinTaylorThree B u x
  | _ => spinTaylorFour B u x

private theorem jet_deriv {n} (B : BilinearForm n) (hB : ∀ x y, B x y = B y x)
    (u : Site n → ℝ) (x : State n) (s : ℝ) (k : ℕ) (hk : k < 4) :
    HasDerivAt (fun s => quadraticSpinJet B u (directionPath u x s) k)
      (quadraticSpinJet B u (directionPath u x s) (k+1)) s := by
  obtain ⟨a,b,c,d⟩ := directionPath_derivatives B hB u x s
  interval_cases k <;> assumption

private theorem jet_bound {n} (B : BilinearForm n) (u : Site n → ℝ) (y : State n)
    (k : ℕ) (hk : k ≤ 4) :
    |quadraticSpinJet B u y k| ≤ (8*‖boundedForm B‖*‖y‖^2)*‖u‖^k := by
  let K := ‖boundedForm B‖ * ‖u‖^k * ‖y‖^2
  have H (i j : ℕ) (ha : i+j=k) : |spinPair B u i j y| ≤ K := by
    simpa only [K,ha] using spinPair_bound B u y i j
  have hn : 0 ≤ K := by dsimp [K]; positivity
  suffices |quadraticSpinJet B u y k| ≤ 8*K by apply this.trans_eq; dsimp [K]; ring
  interval_cases k
  · have h : spinPair B u 0 0 y = B y y := by simp [spinPair,spinPower]
    change |B y y / 2| ≤ _
    rw [←h,abs_div,abs_of_pos (by norm_num : 0 < (2:ℝ))]
    linarith [H 0 0 rfl]
  · exact (H 0 1 rfl).trans (by linarith)
  · change |spinPair B u 1 1 y + spinPair B u 0 2 y| ≤ _
    exact (abs_add_le ..).trans (by linarith [H 1 1 rfl,H 0 2 rfl])
  · change |3*spinPair B u 1 2 y + spinPair B u 0 3 y| ≤ _
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_pos (by norm_num : 0 < (3:ℝ))]
    linarith [H 1 2 rfl,H 0 3 rfl]
  · change |3*spinPair B u 2 2 y + 4*spinPair B u 1 3 y + spinPair B u 0 4 y| ≤ _
    apply (abs_add_le ..).trans
    apply (add_le_add_left (abs_add_le ..) _).trans
    rw [abs_mul,abs_mul]
    norm_num
    linarith [H 2 2 rfl,H 1 3 rfl,H 0 4 rfl]

/-- Derivatives of the product in the same angular direction, by Leibniz's rule. -/
def productSpinJet (a b : ℕ → ℝ) : ℕ → ℝ
  | 0 => a 0*b 0
  | 1 => a 1*b 0 + a 0*b 1
  | 2 => a 2*b 0 + 2*(a 1*b 1) + a 0*b 2
  | 3 => a 3*b 0 + 3*(a 2*b 1) + 3*(a 1*b 2) + a 0*b 3
  | _ => a 4*b 0 + 4*(a 3*b 1) + 6*(a 2*b 2) + 4*(a 1*b 3) + a 0*b 4

private theorem product_jet_deriv (a b : ℝ → ℕ → ℝ) (s : ℝ)
    (H : ∀ i j : ℕ, i < 4 → j < 4 → HasDerivAt (fun t => a t i*b t j)
      (a s (i+1)*b s j + a s i*b s (j+1)) s) (k : ℕ) (hk : k < 4) :
    HasDerivAt (fun t => productSpinJet (a t) (b t) k) (productSpinJet (a s) (b s) (k+1)) s := by
  interval_cases k
  · exact H 0 0 (by decide) (by decide)
  · convert! (H 1 0 (by decide) (by decide)).add (H 0 1 (by decide) (by decide)) using 1
    norm_num [productSpinJet]
    ring
  · convert! (((H 2 0 (by decide) (by decide)).add
      ((H 1 1 (by decide) (by decide)).const_mul 2)).add (H 0 2 (by decide) (by decide))) using 1
    norm_num [productSpinJet]
    ring
  · convert! ((((H 3 0 (by decide) (by decide)).add
      ((H 2 1 (by decide) (by decide)).const_mul 3)).add
      ((H 1 2 (by decide) (by decide)).const_mul 3)).add (H 0 3 (by decide) (by decide))) using 1
    norm_num [productSpinJet]
    ring

def productTaylorBudget {n} (B D : BilinearForm n) (x : State n) : ℝ :=
  16384 * ‖boundedForm B‖ * ‖boundedForm D‖ * ‖x‖^4

theorem quartic_rotation_taylor_three {n} (B D : BilinearForm n)
    (hB : ∀ x y, B x y = B y x) (hD : ∀ x y, D x y = D y x)
    (u : Site n → ℝ) (x : State n) :
    let p := productSpinJet (quadraticSpinJet B u x) (quadraticSpinJet D u x)
    |quadraticValue B (rotateState (fun i => -u i) x) * quadraticValue D (rotateState (fun i => -u i) x) -
      (p 0 + p 1 + p 2/2 + p 3/6)| ≤ productTaylorBudget B D x * ‖u‖^4 / 24 := by
  let a := fun t => quadraticSpinJet B u (directionPath u x t)
  let b := fun t => quadraticSpinJet D u (directionPath u x t)
  let P := fun (k : ℕ) t => productSpinJet (a t) (b t) k
  have H (k : ℕ) (hk : k < 4) (s : ℝ) : HasDerivAt (P k) (P (k+1) s) s :=
    product_jet_deriv a b s (fun i j hi hj =>
      (jet_deriv B hB u x s i hi).mul (jet_deriv D hD u x s j hj)) k hk
  have bound (s : ℝ) : |P 4 s| ≤ productTaylorBudget B D x * ‖u‖^4 := by
    let K := 1024 * ‖boundedForm B‖ * ‖boundedForm D‖ * ‖x‖^4 * ‖u‖^4
    have h (i j : ℕ) (hij : i+j=4) : |a s i*b s j| ≤ K := by
      rw [abs_mul]
      let y := directionPath u x s
      have hy : ‖y‖^4 ≤ (2*‖x‖)^4 := by gcongr; exact directionPath_norm .. 
      calc
        _ ≤ ((8*‖boundedForm B‖*‖y‖^2)*‖u‖^i) * ((8*‖boundedForm D‖*‖y‖^2)*‖u‖^j) :=
          mul_le_mul (jet_bound B u y i (by omega)) (jet_bound D u y j (by omega)) (abs_nonneg _) (by positivity)
        _ = 64 * ‖boundedForm B‖ * ‖boundedForm D‖ * ‖u‖^(i+j)*‖y‖^4 := by rw [pow_add]; ring
        _ ≤ 64 * ‖boundedForm B‖ * ‖boundedForm D‖ * ‖u‖^4*(2*‖x‖)^4 := by rw [hij]; gcongr
        _ = K := by dsimp [K]; ring
    have bound16 : |P 4 s| ≤ 16*K := by
      change |_+_+_+_+_| ≤ _
      apply (abs_add_le ..).trans
      apply (add_le_add_left (abs_add_le ..) _).trans
      apply (add_le_add_left (add_le_add_left (abs_add_le ..) _) _).trans
      apply (add_le_add_left (add_le_add_left (add_le_add_left (abs_add_le ..) _) _) _).trans
      rw [abs_mul 4,abs_mul 6,abs_mul 4]
      norm_num
      simp only [abs_mul] at h
      linarith [h 4 0 rfl,h 3 1 rfl,h 2 2 rfl,h 1 3 rfl,h 0 4 rfl]
    exact bound16.trans_eq (by dsimp [K,productTaylorBudget]; ring)
  have ht := taylor_three_bound (P 0) (P 1) (P 2) (P 3) (P 4) _
    (H 0 (by decide)) (H 1 (by decide)) (H 2 (by decide)) (H 3 (by decide)) (fun s _ => bound s)
  simp only [P,a,b,directionPath_zero] at ht
  simpa only [productSpinJet,quadraticSpinJet,directionPath,one_mul] using ht

end H2Path.Model.ResearchQuestion
