import STV8SiteMass
import DS5Payout
import Unified.Local16.RegBoundsActual

/-! The full martingale for the original regularized path, without a
clock or terminal moment as an additional hypothesis. -/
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

open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open Unified.Local16 (marked_regularized_bounds white_regularized_bounds)
open SHEClosed.Conditional (Scheme)
variable [F.IsComplete P] [F.IsRightContinuous] {j : Stable.Index} {γ : ℝ}
    {X : Paths.Process Ω} {x : Paths.Field Ω} {μ : State}

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem restrict_amount (h : Martingale (fun u w => ((X u w).mass:ℝ)) F P) (t v : ℝ≥0) :
    Martingale (fun u : Icc t v => amount X u.val) (interval F t v) P := by
  have he : amount X = fun u w => ((X u w).mass:ℝ) := by
    funext u w
    exact (DS5.Cut.total_mass _).symm
  rw [he]
  exact ⟨fun u => h.stronglyAdapted u.val,fun {i j} le => h.condExp_ae_eq (i:=i.val) (j:=j.val) le⟩

theorem marked_amount {V : Stable.MarkedPRM j P F} {e : Scheme j.val}
    (sol : MarkedPath V e γ μ X x) (t v : ℝ≥0) :
    Martingale (fun u : Icc t v => amount X u.val) (interval F t v) P :=
  restrict_amount (marked_regularized_bounds sol le_rfl).1.heat.martingale t v

theorem white_amount {V : WhiteNoise P F} {e : Scheme 2}
    (sol : WhitePath V e γ μ X x) (t v : ℝ≥0) :
    Martingale (fun u : Icc t v => amount X u.val) (interval F t v) P :=
  restrict_amount (white_regularized_bounds sol le_rfl).1.heat.martingale t v

end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.marked_amount
#print axioms DS5.RealRows.Sign.white_amount
