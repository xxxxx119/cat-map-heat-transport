import H2Analysis.FinalSupply

noncomputable section
open MeasureTheory Set

namespace H2Path.Model.ResearchQuestion

abbrev BilinearForm (n : ℕ) := State n →ₗ[ℝ] State n →ₗ[ℝ] ℝ

def quadraticValue {n : ℕ} (B : BilinearForm n) (z : State n) : ℝ :=
  B z z / 2

def elasticDrift {n : ℕ} (ω : ℝ) (z : State n) : State n :=
  (z.2, elasticForce ω z.1)

def siteRotation {n : ℕ} (i : Site n) (z : State n) : State n :=
  (0, Pi.single i (quarterTurn (z.2 i)))

/-- 対称な B に対する二次観測量の生成子。分散速度 1/2 に対応する係数は 1/4。 -/
def quadraticGenerator {n : ℕ} (ω : ℝ) (B : BilinearForm n) (z : State n) : ℝ :=
  B z (elasticDrift ω z) +
    (1 / 4 : ℝ) * ∑ i : Site n,
      (B (siteRotation i z) (siteRotation i z) + B z (siteRotation i (siteRotation i z)))

/-- 実際のゲージ解に対する微視時間の期待値恒等式。初期値 z は決定論的。
    条件付き再始動、四次観測量および時間最大の評価は別の証明課題。 -/
def FixedInitialQuadraticDynkin : Prop :=
  ∀ (n : ℕ) (ω ε : ℝ), 0 < ω → 0 < ε →
  ∀ (z : State n) (B : BilinearForm n), (∀ x y, B x y = B y x) →
  ∀ (τ : ℝ) (hτ : 0 ≤ τ),
    let path := fun (s : ℝ) (b : WienerField n) =>
      referenceState ω (wienerAngle ε b) (continuous_wienerAngle ε b) z τ hτ s
    let driftMean := fun s : ℝ =>
      ∫ b : WienerField n, quadraticGenerator ω B (path s b) ∂siteWienerLaw n
    ∀ t ∈ Icc 0 τ,
      Integrable (fun b => quadraticValue B (path t b)) (siteWienerLaw n) ∧
      Integrable (fun b => quadraticGenerator ω B (path t b)) (siteWienerLaw n) ∧
      IntegrableOn driftMean (Icc 0 t) volume ∧
      (∫ b : WienerField n, quadraticValue B (path t b) ∂siteWienerLaw n) =
        quadraticValue B z + ∫ s in Icc 0 t, driftMean s

#check FixedInitialQuadraticDynkin

end H2Path.Model.ResearchQuestion
