import R7Upper
import L43L08.StableUpper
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

open DotCM.Order43

theorem heat_match43 (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (v : Paths.Field Ω) (hv : Paths.PredictableField F.predictable v) :
    markHeat N s hh x hc v = oneHeat N s hh x hc v := by
  rw [← oneHeat_eq N 1 s hh x hc hv]
  funext ω q
  by_cases hz : N.N ω ∈ Gate.beforeLow α s hh x hc
  · obtain ⟨p,hp,hl⟩ := hz
    rw [at_edit N 1 s hh x hc hv hp hl q,markHeat,Gate.sample_eq N s hh x hc _ 0 ω hp hl]
    rfl
  · rw [no_edit N 1 s hh x hc hv hz q]
    simp [markHeat,Gate.sample,hz]

theorem upper_mark43 (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (p : Gate.Prepared N ρ r μ w s hh x hc L T) (n : ℕ) :
    UpperMark N b γ μ s hh x hc (leftDensity (Strong.track (upperReader N r μ L T))) n := by
  have H := upper_mark N (b:=b) ha hr p n
  have hp := amplitude_pred b.scheme γ (upper_predictable N (b:=b) ha hr p)
  unfold UpperMark
  rw [← heat_match43 N s hh x hc _ hp]
  exact H

end DotCM.Fields
#check @DotCM.Fields.heat_match43
#print axioms DotCM.Fields.heat_match43
#check @DotCM.Fields.upper_mark43
#print axioms DotCM.Fields.upper_mark43
