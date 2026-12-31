import STV8CutData
import Unified.L15Boundary.CutPull
/-! The two translated pairs use a common conditional kernel for each
center. Their exceptional sets need not be uniform in the starts. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified.Theory07.Killing Unified.Local16.Strong Unified SheTheorem Unified.Local16
open SHEClosed.Joint (scaling)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
open SHEUnified.Group22.PathReader (leftDensity)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Success.V8
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
set_option maxHeartbeats 1000000
universe v w z
open Local17.Physical (focus powerIndex)
open Dot03Bridge.ScaleScheme (pre pre_interval pre_bounded zoom)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open Local17.Zoom (changed noise field)
open Local17.Zoom.Jump (scaledPRM)
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {E : Type} [MeasurableSpace E] {L L' : Measure E}
    {f g : Reader E} {α γ ξ x : ℝ} {U : Set ℝ}
open SHEUnified.PairFive.Restart
open Group17.StableArray (futureArray)
variable {A : Set Ω} {t : ℝ≥0} {X : Paths.Process Ω} {θ η : Ω → Ω} {N : Ω → E}
    {μ : State} {p : Paths.Field Ω}
open SHEUnified.PairFive.Repair
variable {J : ℕ} {q H c C K k R d : ℝ} {u : ℝ≥0}
variable {Ξ : Type w} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {W : ℝ≥0 → Ξ → ℝ} {a : ℝ} {p' : Trial P F q H a K C (s J)}
    {δ : Ω → State} {ζ : ℝ≥0 → Ω → State}

def EditedJoint (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) (X : Paths.Process Ω)
    (x : ℝ) (A : Set Ω) (t : ℝ≥0) (θ η : Ω → Ω) (L : Measure E) (f : Reader E) :=
  let U := centeredCut x A X t θ
  let V := centeredCut x A X t η
  let Z := record U V
  Measurable Z ∧ (∀ᵐ w ∂P, ∀ s, process Z s w = gap U V s w) ∧
    PairLaw P (post F t) Z A L f (U 0) (V 0) ∧
    JointOnStart P (post F t) Z A L f (U 0) (V 0)

theorem edited_joint [F.IsComplete P] [IsProbabilityMeasure L] [IsProbabilityMeasure L']
    (phy : Physical P F t μ X N L f) (one : Edit P F t N A θ) (two : Edit P F t N A η)
    (h : Translates x L f L' g) (hf : Measurable f) (hg : Measurable g) :
    EditedJoint P F X x A t θ η L' g := by
  obtain ⟨mZ,eq,law⟩ := joint_data phy one two h hf hg
  exact ⟨mZ,eq,law,centered_joint phy one two h hf hg⟩

variable {n : Trial P F q H a K C (s J)} [F.IsComplete P] [F.IsRightContinuous]

theorem white_edited_joint {V : WhiteNoise P F} {reg : Fixed 2}
    (ad : RootAux.Admissible 2 γ) (orig : WhitePath V reg.scheme γ μ X p)
    (edit : EditsAt p' n X (futureWhite V) θ η δ c) (x : ℝ) :
    ∃ (ρ : Measure WhiteData) (_ : IsProbabilityMeasure ρ) (g : Reader WhiteData),
      whiteMaps γ reg.ξ (centerWindow x reg.A) ρ g ∧
      EditedJoint P F X x p'.cut p'.t θ id ρ g ∧
      EditedJoint P F X x n.cut p'.t id η ρ g := by
  obtain ⟨L,hL,K,hK,f,hf,phy⟩ := white_family.{v} reg ad
  obtain ⟨ρ,hρ,K',hK',g,hg,_⟩ := white_family.{v} (centerFixed reg x) ad
  have mf : whiteMaps γ reg.ξ reg.A L f := by
    cases reg with
    | mk ξ hp U hi hb hu =>
      have eq := hu rfl
      subst U
      exact ⟨rfl,hp,K,hK,hf⟩
  have mg : whiteMaps γ reg.ξ (centerWindow x reg.A) ρ g := by
    have e := (centerFixed reg x).full rfl
    change whiteMaps γ (centerFixed reg x).ξ (centerFixed reg x).A ρ g
    generalize centerFixed reg x = reg' at e hg ⊢
    cases reg' with
    | mk ξ hp U hi hb hu =>
      dsimp at e
      subst U
      exact ⟨rfl,hp,K',hK',hg⟩
  have tr := white_translates ad mf mg
  have ph := phy orig p'.t
  exact ⟨ρ,hρ,g,mg,edited_joint ph edit.edit.forward
    (unedited P _ p'.mc) tr hf.measurable hg.measurable,
    edited_joint ph (unedited P _ edit.edit.backward.cut) edit.edit.backward
      tr hf.measurable hg.measurable⟩

theorem marked_edited_joint {j : Stable.Index} {V : Stable.MarkedPRM j P F} {reg : Fixed j.val}
    (ad : RootAux.Admissible j.val γ) (orig : MarkedPath V reg.scheme γ μ X p)
    (edit : EditsAt p' n X (futureArray V) θ η δ c) (x : ℝ) :
    ∃ (ρ : Measure MarkedData) (_ : IsProbabilityMeasure ρ) (g : Reader MarkedData),
      markMaps j γ reg.ξ (centerWindow x reg.A) ρ g ∧
      EditedJoint P F X x p'.cut p'.t θ id ρ g ∧
      EditedJoint P F X x n.cut p'.t id η ρ g := by
  obtain ⟨L,hL,K,hK,f,hf,phy⟩ := marked_family.{v} j reg ad
  obtain ⟨ρ,hρ,K',hK',g,hg,_⟩ := marked_family.{v} j (centerFixed reg x) ad
  have mf : markMaps j γ reg.ξ reg.A L f := by
    exact ⟨reg.pos,reg.interval,reg.bounded j.property.2,K,hK,hf⟩
  have mg : markMaps j γ reg.ξ (centerWindow x reg.A) ρ g := by
    exact ⟨reg.pos,(centerFixed reg x).interval,(centerFixed reg x).bounded j.property.2,
      K',hK',hg⟩
  have tr := marked_translates j ad mf mg
  have ph := phy orig p'.t
  exact ⟨ρ,hρ,g,mg,edited_joint ph edit.edit.forward
    (unedited P _ p'.mc) tr hf.measurable hg.measurable,
    edited_joint ph (unedited P _ edit.edit.backward.cut) edit.edit.backward
      tr hf.measurable hg.measurable⟩

end DS5.Success.V8
#print axioms DS5.Success.V8.white_edited_joint
#print axioms DS5.Success.V8.marked_edited_joint
