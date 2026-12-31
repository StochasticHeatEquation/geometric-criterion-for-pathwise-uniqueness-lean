import STV8DriverReflect
import STV8DriverR25

/-! One site on the actual configuration space. All properties of the
negative trial are calculated using the same forward realization. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.Group19.Killed (Right FixedPull)
open DS5.Success.V8 (pullMass transported_edits)
open Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Sign
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {H a A h K q k b ε : ℝ} {J : ℕ}
    {t r v : ℝ≥0} {S D : Set Ω} {θ η : Ω → Ω} {Z : ℝ≥0 → Ω → ℝ}
open DS5.Config (Sample probLaw driver)
open DS5.Push (upper lower image cell times spaces bandAt)
open Group17.StableArray (futureArray)
open SHEClosed.Actual.Tight.Series (MarkedPath)
open DS5.Gate09 (selected)
variable {j : Stable.Index} {γ C p₀ : ℝ} {he : 0 < ε}
    {p : Origin (Sample j) K q J}
    {W : Sample j → ℝ} {X : Paths.Process (Sample j)} {x : Paths.Field (Sample j)}
    {μ : State}

variable {reg : Fixed j.val}


open DS5.Gate09 (Ticket seed)
open DS5.Grid DS5.Detection
open SHEUnified.PairFive (labels)
open RectangleScreen (Label)
variable {hq : 2 < q} {hk : 0 < K} {small : s J ≤ 1/8}
    {base : Trial (probLaw j) (DS5.Config.F j) q H a K A (s J)}
    {δ : Sample j → State} {S : Set (Sample j)} {B : ℝ}
    {tail : ℝ≥0 → Sample j → State}

open Unified.Local16
variable {β L d ξ radius : ℝ} {N : ℕ} {hA : 0 ≤ A}
    {weight : Label (s J) → Sample j → ℝ}

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 900


abbrev PositivePath (base : Trial (probLaw j) (DS5.Config.F j) q H a K A (s J))
    (he : 0 < ε) (X : Paths.Process (Sample j)) (δ : Sample j → State) (S : Set (Sample j)) :=
  Killed (driver j) base (S.indicator δ) (gapAt S X base.t (editOf base he) id)

structure Chosen {Ω : Type} [m : MeasurableSpace Ω] (F : Filtration ℝ≥0 m)
    (t : ℝ≥0) (condition : (Ω → State) → Set Ω → Prop)
    (pathOf : (Ω → State) → Set Ω → Type)
    (_hk : 0 < K) (_small : s J ≤ 1/8) where
  δ : Ω → State
  cut : Set Ω
  known : Measurable[F t] δ
  gate : condition δ cut
  path : pathOf δ cut

abbrev Site (base : Trial (probLaw j) (DS5.Config.F j) q H a K A (s J))
    (he : 0 < ε) (X : Paths.Process (Sample j)) (k b p₀ : ℝ)
    (hk : 0 < K) (small : s J ≤ 1/8) :=
  Chosen (DS5.Config.F j) base.t (fun δ S => Gate base he X δ S k b 0 p₀)
    (PositivePath base he X) hk small

namespace Site
variable (z : Site base he X k b p₀ hk small)
    (sol : MarkedPath (driver j) reg.scheme γ μ X x) (hA : 0 ≤ A)

def point := z.path.origin hk small
def targetCut := target z.point he z.cut
def back := lowerAt z.point he
def value := full z.cut (editOf base he) X

theorem chartAt : Chart (probLaw j) (DS5.Config.F j) base.t z.cut z.targetCut
    (editOf base he) z.back :=
  chart j base.t base.x he (s_pos J) base.tx.1 small z.gate.mc z.gate.inside

def kept : View (driver j) z.point z.value :=
  z.path.view hk small (fun r hr => ae_of_all _ fun w => by
    rw [← full_gap,tsub_add_cancel_of_le hr.1]
    rfl)

def other := mirror z.point z.targetCut z.back

def flipped : View (driver j) z.other (pullMass z.targetCut z.back z.value) :=
  z.kept.inverse z.chartAt (Opening.after_edit z.point he)

theorem take : ∀ᵐ w ∂(probLaw j).restrict z.cut,
    w ∈ selected base X (editOf base he) z.δ (.marked (driver j)) k b 0 :=
  (ae_restrict_iff' ((DS5.Config.F j).le _ _ z.gate.mc)).mpr
    (z.gate.sel.mono (fun _ h hw => (h hw).1))

theorem cap (hA : 0 ≤ A) : ∀ᵐ w ∂probLaw j, z.value base.t w ≤ A*(s J)^a :=
  full_bound (δ:=z.δ) z.gate.mc (mul_nonneg hA (Real.rpow_nonneg (s_pos J).le _))
    (z.take.mono (fun _ h => ⟨h.2.1,h.2.2.2.1⟩))

include sol in
theorem mart : Martingale (fun r : Icc base.t (2:ℝ≥0) => z.value r.val)
    (interval (DS5.Config.F j) base.t 2) (probLaw j) :=
  full_mart z.chartAt (marked_amount sol base.t 2)

def pos : Trial (probLaw j) (DS5.Config.F j) q H a K A (s J) :=
  z.kept.trial base rfl z.cut z.gate.mc (z.mart sol) (z.cap hA)

def neg : Trial (probLaw j) (DS5.Config.F j) q H a K A (s J) :=
  z.flipped.trial base rfl z.targetCut z.chartAt.dst
    (z.chartAt.mart (Z:=z.value) (z.mart sol))
    (z.chartAt.cap (mul_nonneg hA (Real.rpow_nonneg (s_pos J).le _)) (z.cap hA))

def row : Bool → Trial (probLaw j) (DS5.Config.F j) q H a K A (s J)
  | true => z.pos sol hA
  | false => z.neg sol hA

def stateAt : Bool → Origin (Sample j) K q J
  | true => z.point
  | false => z.other

theorem edits : EditsAt (z.pos sol hA) (z.neg sol hA) X (futureArray (driver j))
    (editOf base he) z.back z.δ b := by
  have pair := DS5.Push.physical_pair (p:=z.pos sol hA) he (s_pos J) small z.gate.inside
  have exit : ExitData (z.pos sol hA) X (editOf base he) id z.δ b :=
    ⟨z.take.mono (fun _ h => h.2.1),z.take.mono (fun _ h => ⟨h.2.2.1,h.2.2.2.1⟩),
      ae_of_all _ (fun w r _ => full_gap _ _ _ _ w r)⟩
  exact transported_edits pair.1 pair.2.1 exit rfl z.kept.rc
    (ae_of_all _ (fun _ _ _ => rfl)) (ae_of_all _ (fun _ _ _ => rfl))

theorem stable (σ : Bool) (c V : ℝ) (me : MeasurableSet ((z.row sol hA σ).success c V)) :
    FarPair.OnStable ((z.row sol hA σ).label C hq hk (s_pos J) me) (driver j) := by
  cases σ
  · exact z.flipped.drive
  · exact z.kept.drive

end Site
end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.Site.edits
#print axioms DS5.RealRows.Sign.Site.stable

