import R5StableRaw
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open G23.JointLaw (MarkedData MarkedLaw)
open Unified.Stable Group17.StableArray
open SHEUnified.Group22.PathReader (leftDensity)
attribute [local instance] Strong.cad_standard
variable {α : Stable.Index} [IsProbabilityMeasure P] (N : MarkedPRM α P F)
    [F.IsComplete P] [F.IsRightContinuous]
    {b : Strong.Fixed α.val} {ρ : Measure MarkedData} {K : Strong.Laws MarkedData}
    [IsMarkovKernel K] {r : Strong.Reader MarkedData} {s h : ℝ≥0} {x c : ℝ} {w : MarkedData → ℝ}
    {L : Set MarkedData} {T : MarkedData → MarkedData} {μ : Strong.State} {hh : 0 < h} {hc : 1 < c}

open Unified.Gaussian Unified.Mild DotCMCompact.SignedMild

theorem stable_off (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (μ : Strong.State) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (mw : Measurable[Gate.markPast N s] w) (k ξ : ℝ) :
    let S := Gate.charge N s hh x hc ξ γ (Gate.ordinary_meas N (b:=b) ha hr μ mw h k)
    ∀ᵐ ω ∂P, ω ∉ {v | 0 < w (fullArray N .all v)} → finiteVersion S ω = 0 := by
  intro S
  refine ae_of_all _ fun ω hω => ?_
  have hw : ¬ 0 < w (fullArray N .all ω) := hω
  have h0 : Gate.sample N s hh x hc (Gate.ordinaryAt N r μ w h k) 0 ω = 0 := by
    simp [Gate.sample,Gate.ordinaryAt,hw]
  have e : S ω = 0 := by
    simp [S,Gate.charge,Gate.changedMass,h0,Gate.active]
  simp [finiteVersion,e]
  rfl

end DotCM.Fields
#check @DotCM.Fields.stable_off
#print axioms DotCM.Fields.stable_off
