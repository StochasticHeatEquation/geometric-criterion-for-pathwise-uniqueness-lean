import STV8DriverPredictable

/-! A forward elapsed compensated integral determines a physical
integral. Its increments agree simultaneously, including both endpoints. -/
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

omit m in
theorem spent_restore (j : Stable.Index) (t T : ℝ≥0) (zero : ∀ w y, g w 0 y = 0) (w : Ω) :
    spent j (mark (restore t g)) w T ≤ spent j (mark g) w T := by
  have eq := Shift.spent_shift j (mark (restore t g)) (fun _ => t) w T
  rw [shift_eq t zero] at eq
  rw [eq,spent]
  have m₁ : MeasurableSet {p : Point | p.1 ≤ T} := measurableSet_le measurable_fst measurable_const
  have m₂ : MeasurableSet {p : Point | t < p.1 ∧ p.1 ≤ t+T} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  rw [← lintegral_indicator m₁,← lintegral_indicator m₂]
  apply lintegral_mono
  intro p
  by_cases hp : p.1 ≤ T
  · rw [indicator_of_mem hp]
    by_cases ha : t < p.1
    · rw [indicator_of_mem (show t < p.1 ∧ p.1 ≤ t+T from
        ⟨ha,hp.trans (le_add_self)⟩)]
    · simp [mark,restore,ha]
  · rw [indicator_of_notMem hp]
    exact bot_le

def future (V : MarkedPRM j P F) (t : ℝ≥0) : MarkedPRM j P (atCut F t) :=
  Shift.stoppedPRM V (τ:=fun _ => t) (isStoppingTime_const F t) ((countable_singleton t).mono (by rintro _ ⟨w,rfl⟩; rfl))

theorem unshift (hi : Compensated (future V t) (mark g) I)
    (zero : ∀ w y, g w 0 y = 0) :
    ∃ M, Compensated V (mark (restore t g)) M ∧
      ∀ᵐ w ∂P, ∀ s, I s w = M (t+s) w - M t w := by
  have hp : MarkedPredictable F (mark (restore t g)) :=
    predictable_lift (H:=restore t g) (lift_field (F:=F) (recover_field hi))
  have hc : LocalCost j P (mark (restore t g)) := by
    intro T
    filter_upwards [hi.localCost T] with w hw using (spent_restore j t T zero w).trans_lt hw
  obtain ⟨M,hm,_⟩ := (V.exists_compensated_iff hp).mpr hc
  have eq := Shift.compensated_shift (τ:=fun _ => t) (E:=future V t)
    (isStoppingTime_const F t) hm (fun _ => rfl)
  rw [shift_eq t zero] at eq
  exact ⟨M,hm,hi.unique eq⟩

end Elapsed
end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.Elapsed.spent_restore
#print axioms DS5.RealRows.Sign.Elapsed.unshift

