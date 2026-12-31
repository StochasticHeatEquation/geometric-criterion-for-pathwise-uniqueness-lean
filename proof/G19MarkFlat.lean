import G19MarkedOutput
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

open SHEClosed.Actual.Limit Slab
open scoped CompactlySupported
attribute [local instance] batch_metric
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {u : Paths.Field Ω} {v : ℕ → Paths.Field Ω} {U : Paths.Process Ω}
    {μ δ : FiniteMeasure ℝ} {a : Stable.Index} {γ : ℝ}


def FlatStage (B : MarkedPRM a P F) (δ : FiniteMeasure ℝ) (b z : Paths.Field Ω) : Prop :=
  ∀ f : CompactlySupportedContinuousMap ℝ ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) f →
    ∃ I : ℝ≥0 → Ω → ℝ, Compensated B (timeMarkField 1 b (flat f.toBoundedContinuousFunction)) I ∧
    ∀ᵐ w ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      (∫ y, (z t.toNNReal w y : ℝ) * f y) =
        (∫ y, f y ∂δ) + 1/2 * (∫ s in Ioc 0 t, ∫ y, (z s.toNNReal w y : ℝ) * deriv (deriv f) y) +
        I t.toNNReal w

theorem flat_iff_average {B : MarkedPRM a P F} {b z : Paths.Field Ω} {J : ℝ≥0 → Test → Ω → ℝ}
    (hJ : MarkTests B b J) : FlatStage B δ b z ↔ Averaged P δ z J := by
  constructor
  · intro h f hf
    obtain ⟨I,hi,e⟩ := h f hf
    have hu := hi.unique (hJ _ (flat_good f.toBoundedContinuousFunction)).1
    filter_upwards [e,hu] with w hw hw'
    filter_upwards [hw] with t ht
    rw [hw' _] at ht
    exact ht
  intro h f hf
  exact ⟨_,(hJ _ (flat_good f.toBoundedContinuousFunction)).1,h f hf⟩

theorem flat_integrals {D B : MarkedPRM a P F}
    (h : Admissible a.val γ) (hu : LocalWeakSolution D γ μ U u)
    (hv : StageFields P F v)
    (eq : ∀ n, FlatStage B δ ((exponent h).stageField n u (v n)) (v n)) :
    ∃ I : ℕ → ℝ≥0 → Test → Ω → ℝ,
      (∀ n, MarkTests B ((exponent h).stageField n u (v n)) (I n)) ∧
      ∀ n, Averaged P δ (v n) (I n) := by
  choose J hJ using fun n => mark_tests B ((exponent h).stage_inputs
    (x:=joinSample (path u) (path (v n))) ⟨hu.paths.predictable,hv.pred n,
      limit_rep hu.paths.predictable (marked_local_full hu),limit_rep (hv.pred n) (hv.localCost n)⟩ n)
  exact ⟨J,hJ,fun n => (flat_iff_average (hJ n)).mp (eq n)⟩

theorem stable_flat_coupling {D B : MarkedPRM a P F} (pair : markedPair D B)
    (h : Admissible a.val γ) (hu : LocalWeakSolution D γ μ U u)
    (hv : StageFields P F v)
    (eq : ∀ n, FlatStage B δ ((exponent h).stageField n u (v n)) (v n)) :
    Nonempty (Coupling.{w} (some a) γ μ δ) := by
  obtain ⟨I,hi,e⟩ := flat_integrals h hu hv eq
  exact stable_coupling pair h hu hv hi e

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.FlatStage
#print axioms SHEUnified.Group19.Triangle.FlatStage
#check @SHEUnified.Group19.Triangle.flat_iff_average
#print axioms SHEUnified.Group19.Triangle.flat_iff_average
#check @SHEUnified.Group19.Triangle.flat_integrals
#print axioms SHEUnified.Group19.Triangle.flat_integrals
#check @SHEUnified.Group19.Triangle.stable_flat_coupling
#print axioms SHEUnified.Group19.Triangle.stable_flat_coupling

