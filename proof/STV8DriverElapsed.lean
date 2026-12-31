import STV8DriverRestore

/-! The physical-time test at v is obtained from the elapsed-time
backward equation, with the ball evaluated on the actual calendar. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.Group19.Killed (Right FixedPull)
open DS5.Success.V8 (pullMass transported_edits)
open Group06.Disjoint Unified.Stable
open FarPair (clk cut mark ds)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Sign
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {H a A h K q k b ε : ℝ} {J : ℕ}
    {t r v : ℝ≥0} {S D : Set Ω} {θ η : Ω → Ω} {Z : ℝ≥0 → Ω → ℝ}

variable {j : Stable.Index} {V : MarkedPRM j P F}
    {g : Ω → ℝ≥0 → ℝ → ℝ} {I : ℝ≥0 → Ω → ℝ}
    {L : Ω → Point → ℝ}

namespace Elapsed

variable [F.IsComplete P] [F.IsRightContinuous]


def Tests (V : MarkedPRM j P F) (t : ℝ≥0) (B : ℝ≥0 → Set ℝ)
    (X : ℝ≥0 → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ v ∈ Icc t 2, ∃ (g : Ω → ℝ≥0 → ℝ → ℝ) (I : ℝ≥0 → Ω → ℝ),
    Compensated (future V t) (mark g) I ∧
    (∀ w r y, r ∉ Ioc 0 (v-t) → g w r y = 0) ∧
    (∀ w r y, r ∈ Ioc 0 (v-t) → y ∉ B (r+t) → g w r y = 0) ∧
    ∀ᵐ w ∂P, ∀ r ≤ v-t, X v (r+t) w = X v t w + I r w

theorem Tests.physical {B : ℝ≥0 → Set ℝ} {X : ℝ≥0 → ℝ≥0 → Ω → ℝ}
    (h : Tests V t B X) : PhysicalTests V t B X := by
  intro v hv
  obtain ⟨g,I,hi,early,inside,law⟩ := h v hv
  have zero : ∀ w y, g w 0 y = 0 := fun w y => early w _ y (fun h => lt_irrefl _ h.1)
  obtain ⟨M,hm,eq⟩ := unshift hi zero
  refine ⟨restore t g,M,hm,?_,ae_of_all _ ?_,?_⟩
  · intro w r y hr
    by_cases ha : t < r
    · simp only [restore,ha,↓reduceIte]
      apply early
      intro he
      exact hr ⟨ha,by
        have le := add_le_add_left he.2 t
        rwa [tsub_add_cancel_of_le ha.le,tsub_add_cancel_of_le hv.1] at le⟩
    · simp [restore,ha]
  · rintro ⟨w,r,y⟩ hr hy
    have ha : t < r := hr.1
    change restore t g w r y = 0
    simp only [restore,ha,↓reduceIte]
    apply inside _ _ _ ⟨tsub_pos_of_lt ha,tsub_le_tsub_right hr.2 t⟩
    rw [tsub_add_cancel_of_le ha.le]
    exact hy
  · filter_upwards [law,eq] with w hw he r hr
    have h₁ := hw (r-t) (tsub_le_tsub_right hr.2 t)
    rw [tsub_add_cancel_of_le hr.1,he,add_tsub_cancel_of_le hr.1] at h₁
    exact h₁

end Elapsed
end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.Elapsed.Tests.physical
