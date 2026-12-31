import R9Stable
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

open SHEClosed.Actual.Tight.Series (MarkedPath)

theorem stable_signed_data (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (p : Gate.Prepared N ρ r μ w s hh x hc L T) (mw : Measurable[Gate.markPast N s] w)
    (hA : Icc (-(1/4):ℝ) (1/4) ⊆ (zoomFixed b hh (Physical.powerIndex α.val γ) x).A) :
    let k := Physical.powerIndex α.val γ
    let S := Gate.charge N s hh x hc ((h:ℝ)^(-k)*b.ξ) γ
      (Gate.ordinary_meas N (b:=b) ha hr μ mw h k)
    let Δ := Gate.relative N r μ s h k x w L T
    ∃ (u : Paths.Field Ω) (H : ℝ≥0 → Ω → ℝ → ℝ),
      SpatialData P (originalZoom F s hh) γ Δ u H ∧
      WeakSigned (Gate.localPRM N s hh x) H Δ 0 (finiteVersion S) := by
  exact stable_weak_actual N (b:=b) ha hr p mw hA
    (stable_order43 N (b:=b) ha hr p (upper_mark43 N (b:=b) ha hr p))

theorem picked_order (α : Stable.Index) {b : Strong.Fixed α.val}
    (ha : RootAux.Admissible α.val γ) (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    {Y : Paths.Process (Sample α)} {v : Paths.Field (Sample α)}
    (sol : MarkedPath (driver α) b.scheme γ μ Y v) :
    ∀ᵐ z ∂probLaw α, ∀ t,
      (Y (s+t) z).toMeasure ≤ (Y (s+t) (picked (driver α) s hh x hc z)).toMeasure := by
  let D := driver α
  obtain ⟨ρ,hρ,K,hK,r,hr,_⟩ := Strong.marked_regular_input.{0} α b.regular ha
  have e := (Strong.marked_original_map (b:=b) sol hr).2
  have mw : Measurable[Gate.markPast D s] (fun _ => (1:ℝ)) := measurable_const
  obtain ⟨L,T,p⟩ := Gate.stable_input D (b:=b) ha hr μ s hh x hc mw
  have ho := stable_order43 D (b:=b) ha hr p (upper_mark43 D (b:=b) ha hr p)
  filter_upwards [e,picked_ae D s hh x hc e,picked_record D (b:=b) ha hr p,ho] with z el er eq hz t
  rw [← el,← er,eq]
  exact hz zero_lt_one t

end DotCM.Fields
#check @DotCM.Fields.stable_signed_data
#print axioms DotCM.Fields.stable_signed_data
#check @DotCM.Fields.picked_order
#print axioms DotCM.Fields.picked_order
