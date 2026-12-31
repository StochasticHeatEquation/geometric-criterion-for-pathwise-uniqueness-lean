import Unified.DotTakeover.Survival.G19CLiteral

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Local17.Physical
open Unified.Local18 (barrierStart smallFee)
open scoped NNReal ENNReal Topology

noncomputable section
namespace SHEUnified.Group19
universe v
local notation "FM" => FiniteMeasure ℝ

/-- All three inequalities refer to the supremum over elapsed time in [0,r/2].
The event is measurable already at the right endpoint of the half step. -/
theorem interval_survival_step_literal {α γ : ℝ}
    (ha : 1 < α ∧ α ≤ 2) (hg : 1 / α ≤ γ ∧ γ < 1) :
    let d := α - α * γ
    let k := powerIndex α γ
    ∃ R ε θ : ℝ, 4 ≤ R ∧ 0 < ε ∧ 0 < θ ∧ θ < (2:ℝ)^(-1/d) ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω} {K : Law},
        Theory15.BoundaryPower P F μ X u K α γ →
        ∀ t : ℝ, 0 < t → ∀ J : Set ℝ, J.Nonempty → J.OrdConnected → shortWidth J t →
          ∀ n : ℕ,
            let G := F (pastTime t n).toNNReal
            let U := originalEvent X J R t k d ε n
            let M := amount X J R t
            let B := ε * t^(k+1/2) * (2:ℝ)^(-(n:ℝ)/d)
            MeasurableSet[F (pastTime t (n+1)).toNNReal] U ∧
            (P[U.indicator (fun _ => (1:ℝ)) | G] ≤ᵐ[P] fun w => M n w / B) ∧
            (P[Uᶜ.indicator (M (n+1)) | G] ≤ᵐ[P] fun w => θ * M n w) ∧
            P[endRead X t J | G] ≤ᵐ[P] M n := by
  obtain ⟨R,C,hr,_,he,hθ,hlt,step⟩ := interval_survival_step_all.{v} ha hg
  let d := α - α * γ
  let j := α * γ
  let k := powerIndex α γ
  refine ⟨R,barrierStart d j C,6 * smallFee d,hr,he,hθ,hlt,?_⟩
  intro Ω m P pr F ic rc μ X u K sol t ht J ne ord width n
  have old := step sol t ht J ne ord width n
  have eq := original_event_eq (power_readings sol).2 ht J R k d j C n
  let U := originalEvent X J R t k d (barrierStart d j C) n
  let E := stageExit X J R t k d j C n
  have eu : U =ᵐ[P] E := by
    filter_upwards [eq] with w hw
    exact hw
  have ei : U.indicator (fun _ => (1:ℝ)) =ᵐ[P] E.indicator (fun _ => (1:ℝ)) := by
    filter_upwards [eq] with w hw
    change w ∈ U ↔ w ∈ E at hw
    by_cases hit : w ∈ U
    · have hE : w ∈ E := hw.mp hit
      rw [Set.indicator_of_mem hit,Set.indicator_of_mem hE]
    have miss : w ∉ E := fun p => hit (hw.mpr p)
    rw [Set.indicator_of_notMem hit,Set.indicator_of_notMem miss]
  refine ⟨Filtration.IsComplete.measurableSet_of_ae_eq
      (exit_meas (power_paths sol) ht ne width R k d j C n) eu,
    (condExp_congr_ae ei).trans_le ?_,
    elapsed_conditional eq (amount X J R t (n+1)) old.2.1,old.2.2⟩
  rw [← level_formula t k d j C n]
  exact old.1

end SHEUnified.Group19
end

#check @SHEUnified.Group19.interval_survival_step_literal
#print axioms SHEUnified.Group19.interval_survival_step_literal
