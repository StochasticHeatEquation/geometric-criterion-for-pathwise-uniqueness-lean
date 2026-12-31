import L40E.Entry

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Restart43.FiniteTable
open Unified Unified.Theory10 Unified.Conv SHEUnified.R2
open scoped Unified.Conv
set_option maxHeartbeats 1400000
local notation "Time" => WithTop ℝ≥0
local notation "FM" => FiniteMeasure ℝ

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {n : ℕ} {T l h s : ℝ≥0} {P : Measure Ω}
  {φ : ℝ → ℝ} {B : ℝ}

open Unified.Theory11.BandClosure

example (l : ℝ≥0) (hs : s ≤ h) (I : Inserts F n) (Y : ℝ≥0 → Ω → FM)
    (ha : Adapted F Y) (ω : Ω) :
    move l (insertOutput (l+s) (restartList l (ha l) I) ω) =
      output freeHeat (window l h I) (Y l) s ω :=
  relative_output hs (ha l) I ω

example (P : Measure Ω) (l : ℝ≥0) (hs : s ≤ h) (ξ : Ω → FM) (I : Inserts F n) :
    ∀ φ : ℝ → ℝ, Measurable φ → ∀ B : ℝ, (∀ y, ‖φ y‖ ≤ B) →
      givenStart (T := T) none ξ (.inserted .empty I) (l+s) φ =ᵐ[P]
        givenStart (T := T) none ξ (.inserted .empty I) l
          (fun y => heatTest (l+s) φ (l,y)) +
        impulseRead s (window l h I) (impulseTest (heatTest s φ)) :=
  closed_ae P l hs ξ I

example (l h : ℝ≥0) (I : Inserts F n) (Y : ℝ≥0 → Ω → FM) (ω : Ω) :
    insertStart 0 (heatTest 0) (Y l) (window l h I) φ ω =
      startRead (Y l) (heatTest 0 φ) ω := by
  have hn (i : Fin n) : ¬ (window l h I).time i ω ≤ ((0 : ℝ≥0) : Time) := by
    intro hi
    obtain ⟨le,gt⟩ := (tick_le l h 0 (I.time i ω)).mp hi
    exact gt (by simpa using le)
  simp only [insertStart,Pi.add_apply,impulseRead,hn,ite_false,Finset.sum_const_zero,add_zero]

example (l h : ℝ≥0) (I : Inserts F n) (ω : Ω) (hh : 0 < h) :
    impulseAt (window l h I) ω (h : Time) = impulseAt I ω ((l+h : ℝ≥0) : Time) := by
  rw [batch,ite_eq_left ⟨hh,le_rfl⟩]

end Unified.Theory11.Restart43.FiniteTable

set_option pp.universes true
#check @Unified.Theory11.Restart43.FiniteTable.clock
#print axioms Unified.Theory11.Restart43.FiniteTable.clock
#check @Unified.Theory11.Restart43.FiniteTable.clock_at
#print axioms Unified.Theory11.Restart43.FiniteTable.clock_at
#check @Unified.Theory11.Restart43.FiniteTable.start_known
#print axioms Unified.Theory11.Restart43.FiniteTable.start_known
#check @Unified.Theory11.Restart43.FiniteTable.tick
#print axioms Unified.Theory11.Restart43.FiniteTable.tick
#check @Unified.Theory11.Restart43.FiniteTable.untop
#print axioms Unified.Theory11.Restart43.FiniteTable.untop
#check @Unified.Theory11.Restart43.FiniteTable.coe_of_le
#print axioms Unified.Theory11.Restart43.FiniteTable.coe_of_le
#check @Unified.Theory11.Restart43.FiniteTable.slots
#print axioms Unified.Theory11.Restart43.FiniteTable.slots
#check @Unified.Theory11.Restart43.FiniteTable.tick_le
#print axioms Unified.Theory11.Restart43.FiniteTable.tick_le
#check @Unified.Theory11.Restart43.FiniteTable.tick_eq
#print axioms Unified.Theory11.Restart43.FiniteTable.tick_eq
#check @Unified.Theory11.Restart43.FiniteTable.tick_event
#print axioms Unified.Theory11.Restart43.FiniteTable.tick_event
#check @Unified.Theory11.Restart43.FiniteTable.tick_stop
#print axioms Unified.Theory11.Restart43.FiniteTable.tick_stop
#check @Unified.Theory11.Restart43.FiniteTable.stopped_le
#print axioms Unified.Theory11.Restart43.FiniteTable.stopped_le
#check @Unified.Theory11.Restart43.FiniteTable.window
#print axioms Unified.Theory11.Restart43.FiniteTable.window
#check @Unified.Theory11.Restart43.FiniteTable.batch
#print axioms Unified.Theory11.Restart43.FiniteTable.batch
#check @Unified.Theory11.Restart43.FiniteTable.ordered
#print axioms Unified.Theory11.Restart43.FiniteTable.ordered
#check @Unified.Theory11.Restart43.FiniteTable.supported
#print axioms Unified.Theory11.Restart43.FiniteTable.supported
#check @Unified.Theory11.Restart43.FiniteTable.simultaneous
#print axioms Unified.Theory11.Restart43.FiniteTable.simultaneous
#check @Unified.Theory11.Restart43.FiniteTable.after_sum
#print axioms Unified.Theory11.Restart43.FiniteTable.after_sum
#check @Unified.Theory11.Restart43.FiniteTable.mass_shift
#print axioms Unified.Theory11.Restart43.FiniteTable.mass_shift
#check @Unified.Theory11.Restart43.FiniteTable.read_after
#print axioms Unified.Theory11.Restart43.FiniteTable.read_after
#check @Unified.Theory11.Restart43.FiniteTable.closed
#print axioms Unified.Theory11.Restart43.FiniteTable.closed
#check @Unified.Theory11.Restart43.FiniteTable.closed_ae
#print axioms Unified.Theory11.Restart43.FiniteTable.closed_ae
#check @Unified.Theory11.Restart43.FiniteTable.restart_read
#print axioms Unified.Theory11.Restart43.FiniteTable.restart_read
#check @Unified.Theory11.Restart43.FiniteTable.strict
#print axioms Unified.Theory11.Restart43.FiniteTable.strict
#check @Unified.Theory11.Restart43.FiniteTable.projected_insert
#print axioms Unified.Theory11.Restart43.FiniteTable.projected_insert
#check @Unified.Theory11.Restart43.FiniteTable.projected
#print axioms Unified.Theory11.Restart43.FiniteTable.projected
#check @Unified.Theory11.Restart43.FiniteTable.move_measure
#print axioms Unified.Theory11.Restart43.FiniteTable.move_measure
#check @Unified.Theory11.Restart43.FiniteTable.move_after
#print axioms Unified.Theory11.Restart43.FiniteTable.move_after
#check @Unified.Theory11.Restart43.FiniteTable.moved
#print axioms Unified.Theory11.Restart43.FiniteTable.moved
#check @Unified.Theory11.Restart43.FiniteTable.restart_output
#print axioms Unified.Theory11.Restart43.FiniteTable.restart_output
#check @Unified.Theory11.Restart43.FiniteTable.field
#print axioms Unified.Theory11.Restart43.FiniteTable.field
#check @Unified.Theory11.Restart43.FiniteTable.free_pulse
#print axioms Unified.Theory11.Restart43.FiniteTable.free_pulse
#check @Unified.Theory11.Restart43.FiniteTable.free_output
#print axioms Unified.Theory11.Restart43.FiniteTable.free_output
#check @Unified.Theory11.Restart43.FiniteTable.projected_output
#print axioms Unified.Theory11.Restart43.FiniteTable.projected_output
#check @Unified.Theory11.Restart43.FiniteTable.relative_output
#print axioms Unified.Theory11.Restart43.FiniteTable.relative_output
#check @Unified.Theory11.Restart43.FiniteTable.given_read
#print axioms Unified.Theory11.Restart43.FiniteTable.given_read
#check @Unified.Theory11.Restart43.FiniteTable.given_field
#print axioms Unified.Theory11.Restart43.FiniteTable.given_field
#check @Unified.Theory11.Restart43.FiniteTable.relative_field
#print axioms Unified.Theory11.Restart43.FiniteTable.relative_field
