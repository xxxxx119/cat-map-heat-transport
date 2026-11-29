import ConditionalSlowQuadraticDynkin

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace H2Path.Model.ResearchQuestion

def heatClock (n : ℕ) (T : ℝ) (s : Icc (0 : ℝ) T) : Icc (0 : ℝ) ((size n)^2*T) :=
  ⟨(size n)^2*s.val, mul_nonneg (sq_nonneg _) s.property.1, mul_le_mul_of_nonneg_left s.property.2 (sq_nonneg _)⟩

theorem heatClock_mono (n : ℕ) (T : ℝ) : Monotone (heatClock n T) :=
  fun s t h => show (size n)^2*s.val ≤ (size n)^2*t.val from
    mul_le_mul_of_nonneg_left (show s.val ≤ t.val from h) (sq_nonneg _)

/-- At macroscopic s, the initial state and the physical Wiener filtration
through microscopic N²s are observed. -/
def diffusiveHeatFiltration (n : ℕ) (e : ℝ≥0) (T : ℝ) :
    Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace (State n × WienerField n)) where
  seq s := jointReferenceWindowFiltration n e _ (heatClock n T s)
  mono' := fun _ _ h => (jointReferenceWindowFiltration n e _).mono (heatClock_mono n T h)
  le' s := (jointReferenceWindowFiltration n e _).le (heatClock n T s)

theorem martingale_heatClock {n : ℕ} {e : ℝ≥0} {T : ℝ} {laws : Laws}
    {V : Icc (0 : ℝ) ((size n)^2*T) → State n × WienerField n → ℝ}
    (hV : Martingale V (jointReferenceWindowFiltration n e _)
      ((slowLaw laws n).prod (siteWienerLaw n))) :
    Martingale (fun t => V (heatClock n T t)) (diffusiveHeatFiltration n e T)
      ((slowLaw laws n).prod (siteWienerLaw n)) :=
  ⟨fun t => hV.1 (heatClock n T t),
    fun s t h => hV.2 (heatClock n T s) (heatClock n T t) (heatClock_mono n T h)⟩

end H2Path.Model.ResearchQuestion
