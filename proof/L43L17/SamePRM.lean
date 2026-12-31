import L43L17.Meet
import L43L17.Pull25
import L43L17.StableEvolution
import L43L17.WhiteEvolution
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open Unified.Stable SheTheorem Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Same43
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a q H K C c h : ℝ} {α : Index}
    {s v : ℝ≥0} {I : ℝ≥0 → Ω → ℝ}

open Unified.Theory07.Killing Unified.Theory10 Unified.Theory10.Window
open Unified.Theory11 Unified.Theory11.Restart43
open Unified.DotTakeover.L44
open SHEUnified.R2
open RegularizedBounds (mass)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {j : ℕ} {p : Origin Ω K q j}
    {X Y : ℝ≥0 → Ω → FiniteMeasure ℝ} {u b d : ℝ≥0 → Ω → ℝ → ℝ}
    {steps : List Stage} {E : SegmentLaw Ω} {B : GlobalLaw Ω} {R : Noise45 Ω}
    [F.IsComplete P]


open Unified.DotTakeover Unified.Theory11.BandClosure FiniteTable
open Unified.Theory11.White43
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
variable [F.IsRightContinuous] {L : ℝ} {U : Set ℝ}



open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open Unified.Local16.Strong
open Unified.Couple.Lip
open SHEUnified.Group19.Killed (Transport Right FixedPull)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (MarkedPath WhitePath)
open Unified.Theory07.Killing (s_pos)
open DS5.Gate09
set_option maxHeartbeats 3000000
variable {γ : ℝ} {μ : FiniteMeasure ℝ} {T : ℝ≥0}
  {U₀ U₁ : Paths.Field Ω} {Z : Paths.Process Ω} {S : Set Ω} {θ : Ω → Ω}

open Unified.Theory07.Killing (s_pos)
open Group17.StableArray (futureArray)
open scoped Classical
variable {reg : Fixed α.val} {D : MarkedPRM α P F} {l : ℝ≥0} {A₀ : ℝ}

open DS5.Config (driver Sample)
open DS5.Push (Switch cell upper lower)

theorem cell_noise (α : Index) (l : ℝ≥0) (x ε h : ℝ) (hh : 0 < h)
    (e : Switch (cell α l x ε h hh)) (z : Sample α) :
    (Shift.prm (driver α) l).N (e.transform z) = (Shift.prm (driver α) l).N z := by
  change Shift.shiftedMeasure (driver α) l (e.transform z) = Shift.shiftedMeasure (driver α) l z
  ext B mB
  unfold Shift.shiftedMeasure
  rw [Measure.restrict_apply mB,Measure.restrict_apply mB,
    (Shift.translate_embed l).comap_apply,(Shift.translate_embed l).comap_apply]
  have hm : MeasurableSet (B ∩ {p : Point | 0 < p.1}) :=
    mB.inter (measurableSet_lt measurable_const measurable_fst)
  apply e.outside ((Shift.translate_embed l).measurableSet_image.mpr hm)
  intro y hy hy'
  rcases hy' with ⟨v,_,rfl⟩
  have h₁ : ((l+v.1 : ℝ≥0):ℝ) ≤ (l:ℝ)-h+h/2 := hy.1.2
  rw [NNReal.coe_add] at h₁
  linarith [v.1.coe_nonneg]

theorem original_future (α : Index) (l : ℝ≥0) (x : ℝ) {ε h : ℝ} (he : 0 < ε) (hh : 0 < h) :
    let D := Shift.prm (driver α) l
    (∀ z, D.N ((upper α l x ε h he hh).transform z) = D.N z) ∧
    ∀ z, D.N ((lower α l x ε h he hh).transform z) = D.N z :=
  ⟨cell_noise α l x ε h hh _,cell_noise α l x ε h hh _⟩

end DS5.RealRows.Same43
