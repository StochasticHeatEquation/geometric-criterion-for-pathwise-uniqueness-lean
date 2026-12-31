import Unified.Local16.StrongFullActual
import Unified.Local16.StrongLaw

/- Identification of G23 joint distributions across different realizations.
The path and every array coordinate are transported at once. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology Unified.Conv RealInnerProductSpace
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
namespace Unified.Local16.Strong
open ClockRoot

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {T R : ℝ≥0} {a γ : ℝ} {μ : FiniteMeasure ℝ}
    {u v : Paths.Field Ω} {X Y : Paths.Process Ω}
    {d : Driver P F a} {c : Scheme a}

open Couple Group17.StableArray
open G23.JointLaw (law path path_agrees path_meas whiteRecord white_meas
  white_unscale WhiteData MarkedData cell Joint Regular WhiteLaw MarkedLaw)
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
universe v

variable {Δ : Type*} [l : MeasurableSpace Δ] {Q : Measure Δ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 l} [G.IsComplete Q] [G.IsRightContinuous]
    {Z : Paths.Process Δ} {z : Paths.Field Δ}

theorem white_joint {W : WhiteNoise P F} {V : WhiteNoise Q G} {b : Fixed 2}
    (hc : Core Q) (x : WhitePath W b.scheme γ μ X u) (y : WhitePath V b.scheme γ μ Z z) :
    law P μ X (whiteRecord W) = law Q μ Z (whiteRecord V) := by
  obtain ⟨Γ,m',R,hR,hc',p,r,j⟩ := white_fiber W V hc
  have hl := white_pull (b:=b) (W:=W) (V:=j.commonWhite)
    j.left (j.left_past F G) (fun _ => .refl _ _) x
  have hr := white_pull (b:=b) (W:=V) (V:=j.commonWhite)
    j.right (j.right_past F G) j.white_agree y
  refine joint_eq x.data y.data (white_meas W) (white_meas V) j.left j.right
    (white_unique (b:=b) hl hr) ?_
  have h := ae_all_iff.mpr (fun i : Sheet .all =>
    j.white_agree ((cell i).rectangle (startQ i.val) (stopQ i.val)))
  filter_upwards [h] with w hw
  exact funext fun i => congrArg (Real.sqrt 2 * ·) (hw i).symm

theorem marked_joint {δ : Stable.Index} {D : Stable.MarkedPRM δ P F}
    {J : Stable.MarkedPRM δ Q G} {b : Fixed δ.val} (hc : Core Q)
    (x : MarkedPath D b.scheme γ μ X u) (y : MarkedPath J b.scheme γ μ Z z) :
    law P μ X (fullArray D .all) = law Q μ Z (fullArray J .all) := by
  obtain ⟨Γ,m',R,hR,hc',p,r,j⟩ := jump_fiber D J hc
  have hl := marked_pull (b:=b) (D:=D) (E:=j.commonJump)
    j.left (j.left_past F G) (fun _ => .refl _ _) x
  have hr := marked_pull (b:=b) (D:=J) (E:=j.commonJump)
    j.right (j.right_past F G) j.jump_agree y
  refine joint_eq x.data y.data (fullArray_meas_filtered D .all)
    (fullArray_meas_filtered J .all) j.left j.right (marked_unique (b:=b) hl hr) ?_
  have hb (s t : ℝ≥0) (a b : ℝ) :
      ∀ᵐ w ∂R, boxValue D s t a b (p w) = boxValue J s t a b (r w) := by
    have u := compensated_lift (E:=j.commonJump) j.left (j.left_past F G)
      (fun _ => .refl _ _) (exists_box D s t a b).choose_spec
    have v := compensated_lift (E:=j.commonJump) j.right (j.right_past F G)
      j.jump_agree (exists_box J s t a b).choose_spec
    exact (u.unique v).mono fun _ h => h t
  have h1 := ae_all_iff.mpr (fun i : Sheet .all =>
    hb (startQ i.val) (stopQ i.val) i.val.2.1 i.val.2.2)
  have h2 := ae_all_iff.mpr (fun i : Address .all => j.jump_agree (asWindow δ i))
  filter_upwards [h1,h2] with w h k
  exact Prod.ext (funext h) (funext fun i => congrArg (fun n : ℕ => (n:ℝ)) (k i).symm)

theorem white_law_unique {V : WhiteNoise Q G} {b : Fixed 2}
    (hc : Core Q) (y : WhitePath V b.scheme γ μ Z z)
    (L : ProbabilityMeasure (Joint WhiteData)) (hx : WhiteLaw.{v} b.regular γ μ L) :
    L = law Q μ Z (whiteRecord V) := by
  obtain ⟨h,S,W,X,u,⟨hd,he⟩,rfl⟩ := hx
  exact white_joint (b:=b) (W:=W) (X:=X) (u:=u) hc ⟨⟨h.power,h.sub⟩,hd,he⟩ y

theorem marked_law_unique {δ : Stable.Index} {J : Stable.MarkedPRM δ Q G} {b : Fixed δ.val}
    (hc : Core Q) (y : MarkedPath J b.scheme γ μ Z z)
    (L : ProbabilityMeasure (Joint MarkedData)) (hx : MarkedLaw.{v} (α:=δ) b.regular γ μ L) :
    L = law Q μ Z (fullArray J .all) := by
  obtain ⟨h,S,D,X,u,⟨hd,he⟩,rfl⟩ := hx
  exact marked_joint (b:=b) (D:=D) (X:=X) (u:=u) hc ⟨⟨h.power,h.sub⟩,hd,he⟩ y

end Unified.Local16.Strong
