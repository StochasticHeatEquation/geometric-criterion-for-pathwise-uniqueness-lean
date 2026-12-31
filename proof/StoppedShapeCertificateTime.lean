import StoppedShapeValueAdapter
import StoppedShapeWeakMean
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
open Unified.DotTakeover.StoppedShapeAll
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {γ a : ℝ} {T : ℝ≥0} {D : PathData Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : FiniteMeasure ℝ}
    [F.IsRightContinuous] [F.IsComplete μ]

/-- This time identity is on the actual process, all finite-measure values
including zero and atomic endpoints, before L18's representation by D.m.
The generator is the same four actual stochastic outputs. -/
theorem unified_certificate_mean (P : Gen.Par) (S : PowerData μ F γ ν X u)
    (law : ∀ᵐ o ∂μ, Realized D X u a (alpha S*γ) T o)
    (ha : 0 < a) (i : ℕ) {h : ℝ} (hh : a ≤ h) (x : ℝ)
    (s j w b₀ f : Polynomial ℝ) (hj : j.eval 0 = 0) :
    Mean μ D i
      (fun (t : ℝ) (o : Ω) =>
        let st := P.stateAt (X t.toNNReal o : Measure ℝ) h x (ha.trans_le hh)
        P.test (Gen.Par.suiteOf s j w b₀ f hj) st.z st.n)
      (fun (t : ℝ) (o : Ω) => certificateTemporalGenerator S P.x₀ P.β P.c h P.k x s j w b₀ (o,t)) := by
  have e := unified_temporal_mean S law ha i hh P.cp P.k x P.exact_xmem P.exact_beta s j w b₀
  have he : (fun (t : ℝ) (o : Ω) =>
        let st := P.stateAt (X t.toNNReal o : Measure ℝ) h x (ha.trans_le hh)
        P.test (Gen.Par.suiteOf s j w b₀ f hj) st.z st.n) =
      (fun (t : ℝ) (o : Ω) => certificateTemporal P.x₀ P.β P.c h P.k x s j w b₀ (X t.toNNReal o)) := by
    funext t o
    exact (P.certificate_values (X t.toNNReal o) (ha.trans_le hh) x s j w b₀ f hj).2.1
  rw [he]
  exact e

#print axioms unified_certificate_mean
end Gen.Par.Physical

