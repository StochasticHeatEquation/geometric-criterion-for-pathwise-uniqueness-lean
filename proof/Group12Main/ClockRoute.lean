import Group12Main.Excess
import Group12Main.UnitPair
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology NNReal ENNReal
open Unified.Local17 Unified.Local17.Physical Unified.Local18
namespace SHEUnified.Group12.Increment
universe v

open SHEUnified.Group12.Drift (occupied occ_meas translated_heat)

variable {i : Option Stable.Index} {α γ R A L : ℝ} {ν δ : FM}

/-- Upstream ordered-increment interface. It suffices to construct the
    pair at unit horizon and check the stopped exponential formula at
    the countable probes for each interval. No survival price is input. -/
def UnitClock (i : Option Stable.Index) (γ : ℝ) : Prop :=
  let α := orderedAlpha i
  ∀ R C : ℝ, 4 ≤ R → 0 < C → windowConstants R C α γ →
  ∀ ν δ : FM, ν ≠ 0 → δ ≠ 0 →
    Unified.Local17.Physical.moment δ 4 < 1 → Unified.Local17.Physical.moment δ 4 < Unified.Local17.Physical.moment ν 4 →
    ∃ w : OrderedWeakPair.{0} i γ ν δ,
      letI := w.m
      letI := w.pr
      ∃ u v : Paths.Field w.Ω, Paths.PathData w.P w.F α ν w.U u ∧
        Paths.PathData w.P w.F α δ w.Z v ∧
        ∀ a b : ℝ, b-a = 1 → clockTests w.P w.Z u v a b R (α-α*γ) (α*γ) C

def Paired (α γ : ℝ) : Prop :=
  ∀ i : Option Stable.Index, orderedAlpha i = α → UnitClock i γ

theorem nonzero_pair_bill (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) (clock : UnitClock i γ) :
    ∃ R A : ℝ, 4 ≤ R ∧ 0 < A ∧ ∀ ν δ : FM, ν ≠ 0 → δ ≠ 0 →
    Unified.Local17.Physical.moment δ 4 < 1 → Unified.Local17.Physical.moment δ 4 < Unified.Local17.Physical.moment ν 4 →
      ∃ w : OrderedWeakPair.{0} i γ ν δ,
        letI := w.m
        unitBill (w.P.map (w.Z 1)) δ R A := by
  let α := orderedAlpha i
  have ap : 0 < α := by
    unfold α
    cases i with
    | none => exact (by norm_num : (0:ℝ)<2)
    | some e => exact zero_lt_one.trans e.property.1
  have hj : 1 ≤ α*γ := by rw [mul_comm]; exact (div_le_iff₀ ap).mp hg.1
  have hd : 0 < α-α*γ := sub_pos.mpr (mul_lt_of_lt_one_right ap hg.2)
  obtain ⟨R,C,hr,hc,prices⟩ := choose_constants α γ
  refine ⟨R,survivalPrice (α-α*γ) (α*γ) C,hr,survival_price_pos _ _ hc,?_⟩
  intro ν δ nz nd small low
  obtain ⟨w,u,v,_,path,tests⟩ := clock R C hr hc prices ν δ nz nd small low
  letI := w.m
  letI := w.pr
  letI := w.rc
  letI := w.ic
  have hu := w.lower.resolve_right (fun h => nz h.1)
  have poles := split_poles (Original.ordered_poles w.upper)
    (Original.ordered_poles hu.2) w.split
  exact ⟨w,excess_survival poles path hr hd hj hc prices.1
    (by rw [sub_add_cancel]; exact prices.2) tests⟩


theorem windows_of_clocks (hg : 1/α ≤ γ ∧ γ < 1) (clock : Paired α γ) :
    DifferenceWindows α γ := by
  intro i e
  obtain ⟨R,A,pr,pa,h⟩ := nonzero_pair_bill (i := i) (γ := γ)
    (by rw [e]; exact hg) (clock i e)
  exact ⟨R,A,by linarith,pa.le,h⟩



end SHEUnified.Group12.Increment
end

#check SHEUnified.Group12.Increment.UnitClock
#print axioms SHEUnified.Group12.Increment.UnitClock
#check SHEUnified.Group12.Increment.Paired
#print axioms SHEUnified.Group12.Increment.Paired
#check SHEUnified.Group12.Increment.nonzero_pair_bill
#print axioms SHEUnified.Group12.Increment.nonzero_pair_bill
#check SHEUnified.Group12.Increment.windows_of_clocks
#print axioms SHEUnified.Group12.Increment.windows_of_clocks
