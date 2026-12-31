import R5Ordinary
import R5Off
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

def Edited (D : MarkedPRM α P F) (b : Strong.Fixed α.val) (γ : ℝ)
    (A : Set Ω) (X Y : Paths.Process Ω) (v : Paths.Field Ω)
    (S : Ω → FiniteMeasure (ℝ≥0 × ℝ)) : Prop :=
  ∀ f, IsTest f → ∃ J, Compensated D
    (fun z => markField 1 (amplitude b.scheme γ v) f z.1 z.2) J ∧
    ∀ᵐ ω ∂P, ω ∈ A → ∀ t ≤ (1:ℝ≥0), IntegrableOn (drift Y f ω) (Ioc 0 (t:ℝ)) volume ∧
      pair (Y t ω) f = pair (X 0 ω) f +
        1/2 * (∫ r in Ioc (0:ℝ) (t:ℝ),drift Y f ω r) + (J t ω - J 0 ω) +
        sourceTest S (block 0 t f) ω

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem swap_stable (N : MarkedPRM α P F) {H : ℝ≥0 → Ω → ℝ → ℝ}
    {S : Ω → FiniteMeasure (ℝ≥0 × ℝ)}
    (d : WeakSigned N H X 0 S) (he : ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω) :
    WeakSigned N H Y 0 S := by
  intro f hf
  obtain ⟨I,i,h⟩ := d f hf
  refine ⟨I,i,?_⟩
  filter_upwards [h,he] with ω hh hω
  intro t ht
  simpa only [drift,hω] using hh t ht

theorem stable_join (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (p : Gate.Prepared N ρ r μ w s hh x hc L T) (mw : Measurable[Gate.markPast N s] w) :
    let k := Physical.powerIndex α.val γ
    let Z := fullArray N .all
    let D := Gate.oneWay L T ∘ Z
    let z := fun e => r (μ,e)
    let A := {ω | 0 < w (Z ω)}
    let X := view s h k x (z ∘ Z)
    let Y := view s h k x (z ∘ D)
    let V := read s h k x (z ∘ D)
    let S := Gate.charge N s hh x hc ((h:ℝ)^(-k)*b.ξ) γ
      (Gate.ordinary_meas N (b:=b) ha hr μ mw h k)
    let Δ := Gate.relative N r μ s h k x w L T
    (∀ᵐ ω ∂P, ω ∈ A → Order s (z ∘ Z) (z ∘ D) ω) →
    Edited (Gate.localPRM N s hh x) (zoomFixed b hh k x) γ A X Y V (finiteVersion S) →
    ∃ (u : Paths.Field Ω) (H : ℝ≥0 → Ω → ℝ → ℝ),
      SpatialData P (originalZoom F s hh) γ Δ u H ∧
      WeakSigned (Gate.localPRM N s hh x) H Δ 0 (finiteVersion S) := by
  intro k Z D z A X Y V S Δ ho up
  let U := before s h k x (z ∘ Z)
  let b' := zoomFixed b hh k x
  have hA : MeasurableSet[F s] A :=
    measurableSet_lt measurable_const (mw.comp (Gate.mark_known N s))
  have hm : MeasurableSet[originalZoom F s hh 0] A := by rwa [originalZoom_time,mul_zero,add_zero]
  have hd : Adapted F (Strong.track (z ∘ D)) := by
    intro t
    exact ((Gate.state_known N (b:=b) ha hr μ t).comp (Gate.upward_known N p t)).comp
      (Gate.mark_known N t)
  obtain ⟨pu,lo⟩ := stable_ordinary N (b:=b) ha hr μ s hh x
  have pv := read_pred s hh k x hd
  refine ⟨field A (read s h k x (z ∘ Z)) V,coeff A b' γ U V,?_,?_⟩
  · exact swap_positive b' (stable_spatial N (b:=b) ha hr p mw ho) (coeff_pred b' γ hm pu pv)
  have e : ∀ᵐ ω ∂P, ∀ t, Δ t ω = selected A X Y t ω := by
    apply matched hh _ ho
    intro t ω
    let B := Gate.atState r μ (s+h*t)
    exact ⟨Gate.restricted w B (B ∘ Gate.oneWay L T) (Z ω),rfl,rfl⟩
  let : (originalZoom F s hh).IsComplete P := by unfold originalZoom; infer_instance
  let : (originalZoom F s hh).IsRightContinuous := by unfold originalZoom; infer_instance
  apply swap_stable _ _ e
  exact stable_raw b' hm (zoom_order hh k x (X:=cut s (z ∘ Z)) (Y:=cut s (z ∘ D)) ho)
    lo up (stable_off N (b:=b) ha hr μ hh x hc mw k _)

end DotCM.Fields
#check @DotCM.Fields.swap_stable
#print axioms DotCM.Fields.swap_stable
#check @DotCM.Fields.stable_join
#print axioms DotCM.Fields.stable_join
