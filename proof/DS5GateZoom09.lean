import CMB106
import DS5GateEdit09
import Dot03Bridge.Shift
import Unified.Local16.StrongRestartActual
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

theorem window_commute (s : ℝ≥0) (hr : 0 < r) (x : ℝ)
    (D : SpatialCell) (a b : ℝ≥0) :
    window hr x (D.rectangle (s/r + a) (s/r + b)) =
      fullBox s hr x (D.rectangle a b) := by
  have hp : 0 < (r:ℝ) := hr
  have eq : (window hr x (D.rectangle (s/r + a) (s/r + b))).carrier =
      (fullBox s hr x (D.rectangle a b)).carrier := by
    ext p
    constructor
    · rintro ⟨hs,hy⟩
      change p.1/r ∈ Ioc ((↑(s/r + a)):ℝ) ((↑(s/r + b)):ℝ) at hs
      simp only [NNReal.coe_add,NNReal.coe_div,mem_Ioc] at hs
      have ho : (p.1-s)/r ∈ Ioc (a:ℝ) (b:ℝ) := by
        rw [sub_div]; exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
      refine ⟨(p.1-s,p.2),⟨⟨ho,hy⟩,(div_pos_iff_of_pos_right hp).mp
        (lt_of_le_of_lt a.2 ho.1)⟩,?_⟩
      ext <;> simp
    rintro ⟨⟨v,y⟩,⟨⟨hs,hy⟩,_⟩,rfl⟩
    change v/r ∈ Ioc (a:ℝ) (b:ℝ) at hs
    refine ⟨?_,by change ((0+y)-x)/Real.sqrt r ∈ D.carrier; rw [zero_add]; exact hy⟩
    change ((s:ℝ)+v)/r ∈ Ioc ((↑(s/r+a)):ℝ) ((↑(s/r+b)):ℝ)
    simp only [NNReal.coe_add,NNReal.coe_div,add_div,mem_Ioc]
    exact ⟨add_lt_add_right hs.1 _,add_le_add_right hs.2 _⟩
  generalize window hr x (D.rectangle (s/r+a) (s/r+b)) = A at eq ⊢
  generalize fullBox s hr x (D.rectangle a b) = B at eq ⊢
  cases A
  cases B
  simp only at eq
  cases eq
  rfl

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem future_commute (W : WhiteNoise P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ) :
    futureWhite (noise W hr x) (s/r) = whiteRecord (whiteAfter W s hr x) := by
  funext z i
  change Real.sqrt 2 * (factor r * W.value
    (window hr x ((cell i).rectangle (s/r + startQ i.val) (s/r + stopQ i.val))) z) = _
  rw [window_commute]
  rfl

theorem zoom_whole (reg : Fixed 2) (hr : 0 < r) (k x : ℝ)
    (hp : 0 < reg.ξ / (r:ℝ)^k) :
    Dot03Bridge.ScaleScheme.zoom hr k x reg.scheme = (whole hp).scheme := by
  unfold Fixed.scheme Dot03Bridge.ScaleScheme.zoom whole
  simp only [Dot03Bridge.ScaleScheme.shift hr,Dot03Bridge.ScaleScheme.pre,reg.full rfl,
    preimage_univ]

theorem zoom_restart (W : WhiteNoise P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ)
    (reg : Fixed 2) (sol : WhitePath W reg.scheme γ μ X u)
    (hp : 0 < reg.ξ / (r:ℝ)^(powerIndex 2 γ))
    (rep : RepresentsFamily (WhiteLaw.{0} (whole hp).regular γ) ρ K f) :
    ∀ᵐ z ∂P, ∀ t, focus r (powerIndex 2 γ) x (X (s+r*t) z) =
      (f (focus r (powerIndex 2 γ) x (X s z),whiteRecord (whiteAfter W s hr x) z)).val t := by
  have hz := Dot03Bridge.ScaleScheme.white hr x sol
  dsimp only at hz
  rw [zoom_whole reg hr _ _ hp] at hz
  have h := white_restart_all (b:=whole hp) hz rep (s/r)
  rw [future_commute] at h
  simpa only [process,mul_add,mul_div_cancel₀ _ hr.ne'] using h

#print axioms window_commute
#print axioms future_commute
#print axioms zoom_whole
#print axioms zoom_restart
end DS5.Gate09
