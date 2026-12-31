import DS5GateZoom09
import CMImageRestart
import Unified.Local16.StrongSharedKernel
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Zoom
open Unified.Local17.Physical (powerIndex focus)
open G23.JointLaw (WhiteData WhiteLaw whiteRecord cell)
open Group17.StableArray (startQ stopQ)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open DotCM.Mix (whole)
open scoped NNReal ENNReal Unified.Conv Topology
namespace DS5.Gate09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 3300000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {γ ξ h : ℝ} {r : ℝ≥0}
    {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : State} {ρ : Measure WhiteData} {K : Laws WhiteData}
    [IsMarkovKernel K] {f : Reader WhiteData} {g : Ω → State}
open DotCM DotCM.Mix
open SHEClosed.Actual.Tight (NoiseRecord totalWhite total_meas)
open DS5.Accepted (encode)
open scoped RealInnerProductSpace

def lens (s : ℝ≥0) (hr : 0 < r) (x : ℝ) (w : NoiseRecord) : WhiteData :=
  fun i => Real.sqrt 2 * (factor r * w (fullBox s hr x (DotCM.Mix.box i)))

theorem lens_meas (s : ℝ≥0) (hr : 0 < r) (x : ℝ) : Measurable (lens s hr x) :=
  measurable_pi_iff.mpr fun _ => measurable_const.mul (measurable_const.mul (measurable_pi_apply _))

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem lens_shift (W : WhiteNoise P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ) (z : Ω) :
    lens s hr x (translate (unitCell (physical s r x)) (totalWhite W z)) =
      encode (DS5.Mass.shiftedCode (whiteAfter W s hr x) z) := by
  funext i
  rw [lens,DotCM.translate,cell_overlap,DS5.Accepted.encode,physical_shift]
  rfl

def focusedCad (s : ℝ≥0) (hr : 0 < r) (k x : ℝ) (v : Cad) : Cad :=
  ⟨fun t => focus r k x (v.val (s+r*t)),
    Jump.cadlag hr k x (X:=fun t (_:Unit) => (tail s v).val t) (w:=()) (tail s v).property⟩

theorem focusedCad_meas (s : ℝ≥0) (hr : 0 < r) (k x : ℝ) :
    Measurable (focusedCad s hr k x) :=
  (measurable_pi_iff.mpr (fun (t : ℝ≥0) => (Local17.Physical.focus_meas r k x).comp
    ((measurable_pi_apply (s+r*t)).comp (measurable_subtypeVal (p:=IsCadlag))))).subtype_mk

theorem read_project (W : WhiteNoise P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ)
    (reg : Fixed 2) (sol : WhitePath W reg.scheme γ μ X u)
    (hp : 0 < reg.ξ / (r:ℝ)^(powerIndex 2 γ))
    (rep : RepresentsFamily (WhiteLaw.{0} (whole hp).regular γ) ρ K f)
    {ρ₀ : Measure WhiteData} {K₀ : Laws WhiteData} [IsMarkovKernel K₀] {f₀ : Reader WhiteData}
    (rep₀ : RepresentsFamily (WhiteLaw.{0} reg.regular γ) ρ₀ K₀ f₀) :
    ∀ᵐ w ∂P.map (totalWhite W),
      focusedCad s hr (powerIndex 2 γ) x (f₀ (μ,wire w)) =
        f (focus r (powerIndex 2 γ) x ((f₀ (μ,wire w)).val s),lens s hr x w) := by
  let k := powerIndex 2 γ
  have ml : Measurable (fun w => f₀ (μ,wire w)) :=
    rep₀.measurable.comp (measurable_const.prodMk wire_meas)
  have mm : Measurable (fun w => focus r k x ((f₀ (μ,wire w)).val s)) :=
    (Local17.Physical.focus_meas _ _ _).comp
      ((measurable_pi_apply s).comp (measurable_subtypeVal.comp ml))
  refine wire_ae W (measurableSet_eq_fun ((focusedCad_meas s hr k x).comp ml)
    (rep.measurable.comp (mm.prodMk (lens_meas s hr x)))) ?_
  filter_upwards [zoom_restart W s hr x reg sol hp rep,(white_original (b:=reg) sol rep₀).2]
    with z hz h
  apply Subtype.ext
  funext t
  change focus r k x ((f₀ (μ,whiteRecord W z)).val (s+r*t)) =
      (f (focus r k x ((f₀ (μ,whiteRecord W z)).val s),
        whiteRecord (whiteAfter W s hr x) z)).val t
  rw [h,h]
  exact hz t

#print axioms lens_meas
#print axioms lens_shift
#print axioms focusedCad_meas
#print axioms read_project
end DS5.Gate09
