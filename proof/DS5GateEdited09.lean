import DS5GateLens09
import DS5GateActualResponse09
import DS5GateInverse09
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
variable {ρ₀ : Measure WhiteData} {K₀ : Laws WhiteData} [IsMarkovKernel K₀] {f₀ : Reader WhiteData}

def edited (W : WhiteNoise P F) (s r : ℝ≥0) (x : ℝ) (μ : State)
    (f₀ : Reader WhiteData) : Paths.Process Ω :=
  fun t z => (f₀ (μ,edit (physical s r x) (whiteRecord W z))).val t

theorem prestate (W : WhiteNoise P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ)
    (reg : Fixed 2) (sol : WhitePath W reg.scheme γ μ X u)
    (rep₀ : RepresentsFamily (WhiteLaw.{0} reg.regular γ) ρ₀ K₀ f₀) :
    ∀ᵐ z ∂P, edited W s r x μ f₀ s z = X s z := by
  have ms : Measurable[arrayPast W s] (atState f₀ μ s) := by
    have hm : Measurable (atState f₀ μ s) :=
      (measurable_pi_apply s).comp (measurable_subtypeVal.comp
        (rep₀.measurable.comp (measurable_const.prodMk measurable_id)))
    have ha := white_reader_adapted (b:=reg) sol rep₀ s
    exact fun _ hs => ⟨hm hs,ha hs⟩
  letI := Stamp.state_polish
  have fix := weight_fixed W (physical s r x) (physical_bounds s hr x).2.1 ms
  filter_upwards [ae_of_ae_map (G23.JointLaw.white_meas W).aemeasurable fix,
    (white_original (b:=reg) sol rep₀).2] with z hz h
  exact hz.trans (h s)

theorem edit_project (W : WhiteNoise P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ)
    (reg : Fixed 2) (sol : WhitePath W reg.scheme γ μ X u)
    (hp : 0 < reg.ξ / (r:ℝ)^(powerIndex 2 γ))
    (rep : RepresentsFamily (WhiteLaw.{0} (whole hp).regular γ) ρ K f)
    (rep₀ : RepresentsFamily (WhiteLaw.{0} reg.regular γ) ρ₀ K₀ f₀) :
    ∀ᵐ z ∂P, ∀ t, focus r (powerIndex 2 γ) x (edited W s r x μ f₀ (s+r*t) z) =
      (f (focus r (powerIndex 2 γ) x (X s z),
        encode (DS5.Mass.shiftedCode (whiteAfter W s hr x) z))).val t := by
  have a := read_project W s hr x reg sol hp rep rep₀
  let B := physical s r x
  filter_upwards [ae_of_ae_map (total_meas W).aemeasurable ((record_CM W (unitCell B)).ae a),
    prestate W s hr x reg sol rep₀] with z hz h t
  have c : wire (translate (unitCell B) (totalWhite W z)) = edit B (whiteRecord W z) :=
    (congrFun (edit_wire B) (totalWhite W z)).symm
  rw [c,lens_shift W s hr x] at hz
  rw [← h]
  exact congrArg (fun a : Cad => a.val t) hz

theorem physical_gap (W : WhiteNoise P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ)
    (reg : Fixed 2) (sol : WhitePath W reg.scheme γ μ X u)
    (hp : 0 < reg.ξ / (r:ℝ)^(powerIndex 2 γ))
    (rep : RepresentsFamily (WhiteLaw.{0} (whole hp).regular γ) ρ K f)
    (rep₀ : RepresentsFamily (WhiteLaw.{0} reg.regular γ) ρ₀ K₀ f₀)
    (hg : Measurable[clock F s hr 0] g) :
    let V := whiteAfter W s hr x
    ∀ᵐ z ∂P, g z = focus r (powerIndex 2 γ) x (X s z) →
    ∀ t ≤ (1:ℝ≥0), edited W s r x μ f₀ (s+r*t) z =
      X (s+r*t) z + lift r (powerIndex 2 γ) x (inc (lowerPath V f g) (upperPath V f g) t z) := by
  intro V
  obtain ⟨ms,J,M,e,j,k,pre,sp⟩ := actual_response V hp sol.range rep hg
  filter_upwards [zoom_restart W s hr x reg sol hp rep,
    edit_project W s hr x reg sol hp rep rep₀,sp] with z hz hz' hs h t ht
  have lo := hz t
  have hi := hz' t
  rw [← h] at lo hi
  exact lift_difference (NNReal.coe_pos.mpr hr) lo hi (hs t ht)

#print axioms prestate
#print axioms edit_project
#print axioms physical_gap
end DS5.Gate09
