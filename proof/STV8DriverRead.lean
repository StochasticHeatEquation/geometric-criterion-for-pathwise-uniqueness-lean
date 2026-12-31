import STV8DriverTable

/-! Each site has the original deterministic-time Brownian reading
and both versions are evaluated at the same sample under the edit. -/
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

set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 900

namespace Site
variable (z : Site base he X k b p₀ hk small)
    (sol : MarkedPath (driver j) reg.scheme γ μ X x) (hA : 0 ≤ A)


theorem first : DS5.Cut.StartReading (z.pos sol hA) z.δ coord Wiener J := by
  apply initial_restricted (p:=z.pos sol hA) (ν:=z.point.ν) small hk (fun _ _ => rfl)
  · filter_upwards [ae_restrict_mem ((DS5.Config.F j).le _ _ z.gate.mc)] with w hw
    have hδ : z.point.δ w = z.δ w := indicator_of_mem hw _
    have e := z.point.entry w
    rw [hδ] at e
    exact e
  · exact z.kept.paired 2 ⟨z.point.time,le_rfl⟩ base.t ⟨le_rfl,z.point.time⟩

theorem before (ad : RootAux.Admissible j.val γ) (hq : 2 < q) (C R : ℝ) :
    Before.{0,0} (z.pos sol hA) (z.neg sol hA) X
      (editOf base he) (futureArray (driver j)) k b p₀ J :=
  before_marked_of_read (D:=C) (hq:=hq) (hk:=hk) (R:=R) ad sol rfl
    (z.edits sol hA) (z.take.mono fun _ h => h.2.2.2.2.1)
    Wiener_brownian (z.first sol hA) z.gate.early (fun _ => z.kept.drive)

theorem same :
    let u := z.pos sol hA
    let n := z.neg sol hA
    ∀ᵐ w ∂(probLaw j).restrict z.cut,
      (∀ r, (z.other.ν r (editOf base he w)).toMeasure = (z.point.ν r w).toMeasure) ∧
      (∀ v r, n.X v r (editOf base he w) = u.X v r w) ∧
      (∀ r, n.mass r (editOf base he w) = u.mass r w) ∧
      ∀ c C, editOf base he w ∈ n.success c C ↔ w ∈ u.success c C := by
  intro u n
  have e := z.edits sol hA
  filter_upwards [z.chartAt.left,ae_restrict_mem ((DS5.Config.F j).le _ _ z.gate.mc),
    e.same rfl] with w l hw eq
  have go : editOf base he w ∈ z.targetCut := e.maps hw
  refine ⟨fun r => ?_,fun v r => ?_,fun r => ?_,eq⟩
  · rw [other,state,indicator_of_mem go,l]
  · change pullMass z.targetCut z.back (z.kept.read v) r (editOf base he w) = _
    rw [pullMass,indicator_of_mem go,l]
    rfl
  · change pullMass z.targetCut z.back z.kept.live r (editOf base he w) = _
    rw [pullMass,indicator_of_mem go,l]
    rfl

end Site
end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.Site.first
#print axioms DS5.RealRows.Sign.Site.before
#print axioms DS5.RealRows.Sign.Site.same
