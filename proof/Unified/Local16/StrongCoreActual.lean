import Unified.Local16.StrongTransport
import Unified.CoupleMap

/- The comparison on the relative product uses the actual two driving
fields. Only one reference solution needs to live on a completed standard
Borel space. The original space may be arbitrary. -/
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

open Couple

theorem white_core {W : WhiteNoise P F} {b : Fixed 2} (hc : Core P)
    (x : WhitePath W b.scheme γ μ X u) :
    ∃ k : (WhiteIndex → ℝ) → Couple.Trajectory, Realizes P X (whiteCode W) k := by
  obtain ⟨Δ,m',Q,hQ,hc',p,r,j⟩ := joining_exists (whiteInput_le W) hc
  have hl := white_pull (b:=b) (W:=W) (V:=sharedWhite W j)
    j.left (j.left_past F) (fun _ => .refl _ _) x
  have hr := white_pull (b:=b) (W:=W) (V:=sharedWhite W j)
    j.right (j.right_past F) (fun A => j.agree (whiteInput_value W A)) x
  exact j.realizes hc (measurable_whiteCode W) (whiteCode_le W)
    (whiteInput_le_augment W) x.data.adapted x.data.cadlag
    (white_unique (b:=b) hl hr)

theorem marked_core {δ : Stable.Index} {D : Stable.MarkedPRM δ P F} {b : Fixed δ.val}
    (hc : Core P) (x : MarkedPath D b.scheme γ μ X u) :
    ∃ k : (JumpIndex → ℝ) → Couple.Trajectory, Realizes P X (jumpCode D) k := by
  obtain ⟨Δ,m',Q,hQ,hc',p,r,j⟩ := joining_exists (jumpInput_le D) hc
  have hl := marked_pull (b:=b) (D:=D) (E:=sharedJump D j)
    j.left (j.left_past F) (fun _ => .refl _ _) x
  have hr := marked_pull (b:=b) (D:=D) (E:=sharedJump D j)
    j.right (j.right_past F) (fun A => j.agree_nat (jumpInput_count D A)) x
  exact j.realizes hc (measurable_jumpCode D) (jumpCode_le D)
    (jumpInput_le_augment D) x.data.adapted x.data.cadlag
    (marked_unique (b:=b) hl hr)

variable {Δ : Type*} [l : MeasurableSpace Δ] {Q : Measure Δ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 l} [G.IsComplete Q] [G.IsRightContinuous]
    {Z : Paths.Process Δ} {z : Paths.Field Δ}

theorem white_reference {W : WhiteNoise P F} {V : WhiteNoise Q G} {b : Fixed 2}
    (hc : Core Q) (x : WhitePath W b.scheme γ μ X u) (y : WhitePath V b.scheme γ μ Z z)
    {k : (WhiteIndex → ℝ) → Couple.Trajectory} (hk : Realizes Q Z (whiteCode V) k) :
    Realizes P X (whiteCode W) k := by
  obtain ⟨Γ,m',R,hR,hc',p,r,j⟩ := white_fiber W V hc
  have hl := white_pull (b:=b) (W:=W) (V:=j.commonWhite)
    j.left (j.left_past F G) (fun _ => .refl _ _) x
  have hr := white_pull (b:=b) (W:=V) (V:=j.commonWhite)
    j.right (j.right_past F G) j.white_agree y
  exact j.realizes (measurable_whiteCode W) x.data.adapted x.data.cadlag hk
    (white_unique (b:=b) hl hr)

theorem marked_reference {δ : Stable.Index} {D : Stable.MarkedPRM δ P F}
    {J : Stable.MarkedPRM δ Q G} {b : Fixed δ.val}
    (hc : Core Q) (x : MarkedPath D b.scheme γ μ X u) (y : MarkedPath J b.scheme γ μ Z z)
    {k : (JumpIndex → ℝ) → Couple.Trajectory} (hk : Realizes Q Z (jumpCode J) k) :
    Realizes P X (jumpCode D) k := by
  obtain ⟨Γ,m',R,hR,hc',p,r,j⟩ := jump_fiber D J hc
  have hl := marked_pull (b:=b) (D:=D) (E:=j.commonJump)
    j.left (j.left_past F G) (fun _ => .refl _ _) x
  have hr := marked_pull (b:=b) (D:=J) (E:=j.commonJump)
    j.right (j.right_past F G) j.jump_agree y
  exact j.realizes (measurable_jumpCode D) x.data.adapted x.data.cadlag hk
    (marked_unique (b:=b) hl hr)

end Unified.Local16.Strong
