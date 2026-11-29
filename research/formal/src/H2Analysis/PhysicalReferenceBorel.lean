import H2Analysis.PhysicalSupply
import H2Analysis.ReferenceMeasurable

noncomputable section
open Set MeasureTheory

namespace H2Path.Model

/-- Joint continuity of the actual Wiener-driven physical reference in the
original sample, all site paths in the compact-open topology, and macroscopic time. -/
theorem continuous_physicalReference {T : ℝ} (hT : 0 ≤ T) (ω : ℝ) (ε : ℕ → ℝ) (n : ℕ) :
    Continuous (fun x : DrivenSample n × Icc 0 T => physicalReference ω ε T hT n x.1 x.2) := by
  let N := (size n)^2
  have hN : 0 ≤ N := sq_nonneg _
  have ha (i : Site n) : Continuous (fun x : DrivenSample n × ℝ => wienerAngle (ε n) x.1.2 x.2 i) := by
    unfold wienerAngle
    fun_prop
  have hu := continuous_referenceState_family ω (fun p : DrivenSample n => wienerAngle (ε n) p.2)
    (fun p => continuous_wienerAngle (ε n) p.2) ha (fun p => p.1.1)
    (continuous_fst.comp continuous_fst) (mul_nonneg hN hT)
  let scale (t : Icc 0 T) : Icc 0 (N*T) :=
    ⟨N*t, mul_nonneg hN t.2.1, mul_le_mul_of_nonneg_left t.2.2 hN⟩
  have hsc : Continuous scale := Continuous.subtype_mk
    (continuous_const.mul continuous_subtype_val) _
  exact hu.comp (continuous_fst.prodMk (hsc.comp continuous_snd))

theorem measurable_physicalReference {T : ℝ} (hT : 0 ≤ T) (ω : ℝ) (ε : ℕ → ℝ) (n : ℕ) :
    Measurable (fun x : DrivenSample n × Icc 0 T => physicalReference ω ε T hT n x.1 x.2) :=
  (continuous_physicalReference hT ω ε n).measurable

end H2Path.Model
