import STV8DriverSite

/-! Supply the actual R16 table with the physical L43 versions. The
same grid label indexes the measured path and its lower-edit image. -/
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

variable (sol : MarkedPath (driver j) reg.scheme γ μ X x) (hA : 0 ≤ A)
    (E : DS5.RealRows.Eligible (DS5.Config.F j) X weight k β L d C N)
    (z : ∀ i : labels (s J),
      Site (seed (probLaw j) q H K hA E (s_pos J) i) he X k b p₀ hk small)


def table : Actual j q H (k+1/2) K A (s J) weight (s_pos J) J hq hk C ε he where
  d := fun σ i => (z i).row sol hA σ
  time := by
    intro σ i
    have eq := (seed_site (q:=q) (H:=H) (K:=K) E i hA).1
    cases σ <;> exact eq
  centre := by intro σ i; cases σ <;> rfl
  weights := by intro σ i; cases σ <;> exact EventuallyEq.rfl
  ν := fun σ i => ((z i).stateAt σ).ν
  δ := fun i => (z i).δ
  entry := by
    intro i
    filter_upwards [ae_restrict_mem ((DS5.Config.F j).le _ _ (z i).gate.mc)] with w hw
    have hδ : (z i).point.δ w = (z i).δ w := indicator_of_mem hw _
    have e := (z i).point.entry w
    rw [hδ] at e
    exact e
  ball := by intro σ i _ r hr; cases σ <;> rfl
  sup := by
    intro σ i _ r hr
    cases σ
    · exact ae_of_all _ ((z i).other.support hr)
    · exact ae_of_all _ ((z i).point.support hr)
  mass := by
    intro σ i _ r hr
    cases σ
    · exact (z i).flipped.version r hr
    · exact (z i).kept.version r hr
  pair := by
    intro σ i _ v hv r hr
    cases σ
    · exact (z i).flipped.paired v hv r hr
    · exact (z i).kept.paired v hv r hr
  driver_eq := fun σ i c V me => (z i).stable sol hA σ c V me
  inside := fun i => (z i).gate.inside

theorem table_linked :
    (table (hq:=hq) sol hA E z).linked X k b p₀ := by
  intro i
  have e := (z i).edits sol hA
  exact ⟨rfl,(z i).take,(z i).gate.early,e.exit.matching,e.minusMass,
    e.plusRight,e.minusRight,e.killed⟩

theorem table_opening :
    let a := (table (hq:=hq) sol hA E z).field small
    a.marked (driver j) hq hk C (1+ε) ∧
      a.opening X (futureArray (driver j)) k b p₀ :=
  ⟨(table sol hA E z).mark small,(table sol hA E z).opening small (table_linked sol hA E z)⟩

end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.table
#print axioms DS5.RealRows.Sign.table_linked
#print axioms DS5.RealRows.Sign.table_opening
