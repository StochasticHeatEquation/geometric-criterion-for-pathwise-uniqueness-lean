import R8Past
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Conv
open scoped Unified.Conv InnerProductSpace RealInnerProductSpace
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open G23.JointLaw (MarkedData MarkedLaw)
open Unified.Stable Group17.StableArray
open SHEUnified.Group22.PathReader (leftDensity)
attribute [local instance] Strong.cad_standard
variable {α : Stable.Index} [IsProbabilityMeasure P] (N : MarkedPRM α P F)
    [F.IsComplete P] [F.IsRightContinuous]
    {b : Strong.Fixed α.val} {ρ : Measure MarkedData} {K : Strong.Laws MarkedData}
    [IsMarkovKernel K] {r : Strong.Reader MarkedData} {s h : ℝ≥0} {x c : ℝ} {w : MarkedData → ℝ}
    {L : Set MarkedData} {T : MarkedData → MarkedData} {μ : Strong.State} {hh : 0 < h} {hc : 1 < c}
open DS5.Config (Sample probLaw driver)

open Unified.Gaussian Unified.Mild DotCMCompact.SignedMild

def testMark {a : ℝ} (b : Strong.Fixed a) (γ : ℝ) (f : ℝ → ℝ)
    (u : Paths.Field Ω) (z : Ω × Point) :=
  markField 1 (amplitude b.scheme γ u) f z.1 z.2

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem testMark_pred {a : ℝ} (b : Strong.Fixed a) (γ : ℝ) {f : ℝ → ℝ} (hf : IsTest f)
    (hu : Paths.PredictableField F.predictable u) : MarkedPredictable F (testMark b γ f u) :=
  markField_predictable (amplitude_pred b.scheme γ hu) 1 hf.1.continuous.measurable

theorem stable_read (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (μ : Strong.State) (s : ℝ≥0) (hh : 0 < h) (x : ℝ) :
    let k := Physical.powerIndex α.val γ
    let z := fun ω => r (μ,fullArray N .all ω)
    let X := view s h k x z
    let U := read s h k x z
    ∀ f, IsTest f → ∃ I, Compensated (Gate.localPRM N s hh x)
      (testMark (zoomFixed b hh k x) γ f U) I ∧
      ∀ᵐ ω ∂P, ∀ t ≤ (1:ℝ≥0), IntegrableOn (drift X f ω) (Ioc 0 (t:ℝ)) volume ∧
        pair (X t ω) f = pair (X 0 ω) f +
          1/2 * (∫ d in Ioc (0:ℝ) (t:ℝ),drift X f ω d) + (I t ω - I 0 ω) := by
  intro k z X U f hf
  have sol := Strong.realize_marked N μ (b:=b) ha hr
  obtain ⟨I,j,e⟩ := (stable_ordinary N (b:=b) ha hr μ s hh x).2 f hf
  have hp := read_pred s hh k x (z:=z) sol.data.adapted
  let : (originalZoom F s hh).IsComplete P := by unfold originalZoom; infer_instance
  let : (originalZoom F s hh).IsRightContinuous := by unfold originalZoom; infer_instance
  refine ⟨I,j.congr_field (testMark_pred _ _ hf hp) ?_,e⟩
  have hn : ∀ᵐ z ∂P.prod (intensity α), z.2.1 ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae (no_fixed_time α 0)
  filter_upwards [hn] with y hy
  have ht : 0 < y.2.1 := lt_of_le_of_ne bot_le hy.symm
  change testMark (zoomFixed b hh k x) γ f (before s h k x z) y = testMark (zoomFixed b hh k x) γ f (read s h k x z) y
  simp only [testMark,markField,amplitude,before_at s hh k x z y.1 ht]

end DotCM.Fields
#check @DotCM.Fields.testMark_pred
#print axioms DotCM.Fields.testMark_pred
#check @DotCM.Fields.stable_read
#print axioms DotCM.Fields.stable_read
