import H2Analysis.ReferenceFlow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

noncomputable section
open Set Filter Metric
open scoped NNReal Topology

namespace H2Path.Model

/-- Uniform dependence of integral curves on parameters on a compact time interval.
The vector field has a common Lipschitz constant in the state. Its value on each
fixed base solution is continuous jointly in the varying parameter and in time. -/
theorem continuous_parametric_curves {P E : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} (hT : 0 ≤ T)
    (K : ℝ≥0) (F : P → ℝ → E → E) (u : P → ℝ → E)
    (hsol : ∀ p, IsIntegralCurveOn (u p) (F p) (Icc 0 T))
    (hini : Continuous (fun p => u p 0))
    (hl : ∀ p t, LipschitzWith K (F p t))
    (hF : ∀ p, Continuous (fun x : P × Icc 0 T => F x.1 x.2 (u p x.2))) :
    Continuous (fun x : P × Icc 0 T => u x.1 x.2) := by
  let I := Icc (0:ℝ) T
  let U (p : P) : C(I,E) := ⟨fun t => u p t, (hsol p).continuousOn.domRestrict⟩
  have ht (p : P) (t : ℝ) (hlt : t ∈ Ico 0 T) :
      HasDerivWithinAt (u p) (F p t (u p t)) (Ici t) t := by
    apply (hsol p t ⟨hlt.1, hlt.2.le⟩).mono_of_mem_nhdsWithin
    exact Filter.mem_of_superset (Icc_mem_nhdsGE hlt.2) (Icc_subset_Icc_left hlt.1)
  have hU : Continuous U := by
    apply continuous_iff_continuousAt.mpr
    intro p
    let V : C(P × I,E) := ⟨_, hF p⟩
    let δ := fun q => dist (u q 0) (u p 0)
    let err := fun q => dist (V.curry p) (V.curry q)
    let bound := fun q => gronwallBound (δ q) K (err q) T
    have hver (q : P) (t : I) :
        dist (F p t (u p t)) (F q t (u p t)) ≤ err q :=
      ContinuousMap.dist_apply_le_dist (f := V.curry p) (g := V.curry q) t
    have hest (q : P) : dist (U q) (U p) ≤ bound q := by
      let : Nonempty I := ⟨⟨0, le_rfl, hT⟩⟩
      apply ContinuousMap.dist_le_iff_of_nonempty.mpr
      intro t
      have h := dist_le_of_approx_trajectories_ODE (hl q)
        (hsol q).continuousOn (ht q) (fun s _ => (dist_self _).le)
        (hsol p).continuousOn (ht p) (fun s hs => hver q ⟨s,hs.1,hs.2.le⟩)
        (le_refl (δ q)) t t.2
      simp only [zero_add, sub_zero] at h
      exact h.trans ((gronwallBound_mono dist_nonneg dist_nonneg K.2) t.2.2)
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) hest
    have hcδ : Continuous δ := hini.dist continuous_const
    have hce : Continuous err := continuous_const.dist V.curry.continuous
    have hbc : Continuous bound := by
      by_cases hK : (K:ℝ) = 0
      · simp only [bound, hK, gronwallBound_K0]
        fun_prop
      · simp only [bound, gronwallBound_of_K_ne_0 hK]
        fun_prop
    have hp0 : bound p = 0 := by simp [bound, δ, err, gronwallBound_ε0]
    exact hp0 ▸ (hbc.continuousAt (x := p)).tendsto
  exact continuous_eval.comp (hU.comp continuous_fst |>.prodMk continuous_snd)

private theorem continuous_rotateState_apply {P : Type*} [TopologicalSpace P] {n : ℕ}
    {a : P → Site n → ℝ} {z : P → State n} (ha : ∀ i, Continuous (fun p => a p i))
    (hz : Continuous z) : Continuous (fun p => rotateState (a p) (z p)) := by
  apply hz.fst.prodMk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro d
  have hp (j : Fin 2) : Continuous (fun p => (z p).2 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hz.snd)
  by_cases hd : d = 0 <;> simp only [undoClockRotation, hd, ite_true, ite_false] <;> fun_prop

private theorem continuous_referenceVelocity_apply {P : Type*} [TopologicalSpace P] {n : ℕ}
    (ω : ℝ) {a : P → Site n → ℝ} {z : P → State n} (ha : ∀ i, Continuous (fun p => a p i))
    (hz : Continuous z) : Continuous (fun p => referenceVelocity ω (a p) (z p)) := by
  have hq (i : Site n) (d : Fin 2) : Continuous (fun p => (z p).1 i d) :=
    (continuous_apply d).comp ((continuous_apply i).comp hz.fst)
  have hp (i : Site n) (d : Fin 2) : Continuous (fun p => (z p).2 i d) :=
    (continuous_apply d).comp ((continuous_apply i).comp hz.snd)
  apply Continuous.prodMk <;> apply continuous_pi <;> intro i <;> apply continuous_pi <;> intro d
  all_goals by_cases hd : d = 0 <;>
    simp only [undoClockRotation, elasticForce, hd, ite_true, ite_false] <;> fun_prop

/-- Joint continuity in the parameters and physical time of the reference in
the original variables, for any continuously parametrized family of angle paths. -/
theorem continuous_referenceState_family {P : Type*} [TopologicalSpace P] {n : ℕ}
    (ω : ℝ) (θ : P → ℝ → Site n → ℝ) (hpath : ∀ p i, Continuous (fun t => θ p t i))
    (ha : ∀ i, Continuous (fun x : P × ℝ => θ x.1 x.2 i)) (z : P → State n)
    (hz : Continuous z) {T : ℝ} (hT : 0 ≤ T) :
    Continuous (fun x : P × Icc 0 T => referenceState ω (θ x.1) (hpath x.1) (z x.1) T hT x.2) := by
  let u (p : P) := referenceCurve ω (θ p) (hpath p) (rotateState (θ p 0) (z p)) T hT
  let F (p : P) (t : ℝ) := referenceVelocity ω (θ p t)
  have hsol p : IsIntegralCurveOn (u p) (F p) (Icc 0 T) := referenceCurve_solves _ _ _ _ _ _
  have hu0 : Continuous (fun p => u p 0) := by
    simp only [u, referenceCurve_initial]
    exact continuous_rotateState_apply (fun i => (ha i).comp (continuous_id.prodMk continuous_const)) hz
  have hae (i : Site n) : Continuous (fun x : P × Icc 0 T => θ x.1 x.2 i) :=
    (ha i).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hu := continuous_parametric_curves hT (referenceBound ω) F u hsol hu0
    (fun p t => referenceVelocity_lipschitz ω (θ p t))
    (fun p => continuous_referenceVelocity_apply ω hae ((hsol p).continuousOn.domRestrict.comp continuous_snd))
  exact continuous_rotateState_apply (fun i => (hae i).neg) hu

/-- Canonical continuous-path inputs carry the compact-open topology; evaluation
of the physical reference on its prescribed horizon is Borel jointly in all inputs. -/
theorem measurable_referenceState_angles {n : ℕ} (ω : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    Measurable (fun x : (State n × (Site n → C(ℝ,ℝ))) × Icc 0 T =>
      referenceState ω (fun t i => x.1.2 i t) (fun i => (x.1.2 i).continuous) x.1.1 T hT x.2) := by
  let P := State n × (Site n → C(ℝ,ℝ))
  let θ := fun (p : P) (t : ℝ) (i : Site n) => p.2 i t
  have ha (i : Site n) : Continuous (fun x : P × ℝ => θ x.1 x.2 i) :=
    continuous_eval.comp (((continuous_apply i).comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
  exact (continuous_referenceState_family ω θ (fun p i => (p.2 i).continuous)
    ha Prod.fst continuous_fst hT).measurable

end H2Path.Model
