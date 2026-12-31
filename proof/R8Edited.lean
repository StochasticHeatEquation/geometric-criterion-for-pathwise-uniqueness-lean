import R8Sample
import R8Charge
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
open Zoom.Jump (markUnit mark_unit_pos)


theorem stable_edited (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (p : Gate.Prepared N ρ r μ w s hh x hc L T) (mw : Measurable[Gate.markPast N s] w)
    (hA : Icc (-(1/4):ℝ) (1/4) ⊆ (zoomFixed b hh (Physical.powerIndex α.val γ) x).A) :
    let k := Physical.powerIndex α.val γ
    let X := view s h k x (fun ω => r (μ,fullArray N .all ω))
    let Y := view s h k x (upperReader N r μ L T)
    let v := read s h k x (upperReader N r μ L T)
    let S := Gate.charge N s hh x hc ((h:ℝ)^(-k) * b.ξ) γ
      (Gate.ordinary_meas N (b:=b) ha hr μ mw h k)
    Edited (Gate.localPRM N s hh x) (zoomFixed b hh k x) γ {ω | 0 < w (fullArray N .all ω)}
      X Y v (finiteVersion S) := by
  intro k X Y v S f hf
  have hg := (div_pos zero_lt_one (zero_lt_one.trans ha.lower)).trans_le ha.power
  obtain ⟨J,j,H⟩ := stable_effect N (b:=b) ha hr p f hf
  refine ⟨J,j,?_⟩
  filter_upwards [H,active_sample N (b:=b) ha hr p k hA] with ω e g hw t ht
  have ee := charge_identity N s hh x hc (Gate.ordinary_meas N (b:=b) ha hr μ mw h k)
    (zoomFixed b hh k x) hg.le v ω t f (g hw)
  obtain ⟨d,eq⟩ := e t ht
  refine ⟨d,eq.trans ?_⟩
  exact congrArg (_ + ·) ee

theorem stable_weak_actual (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (p : Gate.Prepared N ρ r μ w s hh x hc L T) (mw : Measurable[Gate.markPast N s] w)
    (hA : Icc (-(1/4):ℝ) (1/4) ⊆ (zoomFixed b hh (Physical.powerIndex α.val γ) x).A) :
    let k := Physical.powerIndex α.val γ
    let z := fun ω => r (μ,fullArray N .all ω)
    let z' := upperReader N r μ L T
    let S := Gate.charge N s hh x hc ((h:ℝ)^(-k)*b.ξ) γ
      (Gate.ordinary_meas N (b:=b) ha hr μ mw h k)
    let Δ := Gate.relative N r μ s h k x w L T
    (∀ᵐ ω ∂P, 0 < w (fullArray N .all ω) → Order s z z' ω) →
    ∃ (u : Paths.Field Ω) (H : ℝ≥0 → Ω → ℝ → ℝ),
      SpatialData P (originalZoom F s hh) γ Δ u H ∧
      WeakSigned (Gate.localPRM N s hh x) H Δ 0 (finiteVersion S) := by
  intro k z z' S Δ ho
  exact stable_join N (b:=b) ha hr p mw ho (stable_edited N (b:=b) ha hr p mw hA)

end DotCM.Fields
#check @DotCM.Fields.stable_edited
#print axioms DotCM.Fields.stable_edited
#check @DotCM.Fields.stable_weak_actual
#print axioms DotCM.Fields.stable_weak_actual
