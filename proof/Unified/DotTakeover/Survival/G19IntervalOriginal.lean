import Unified.DotTakeover.Survival.G19IntervalExact
import Unified.DotTakeover.Survival.G19GivenPower

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Local17.Physical Unified.Theory03.Forward
open scoped NNReal ENNReal Topology Pointwise

noncomputable section
namespace SHEUnified.Group19
universe v
local notation "FM" => FiniteMeasure ℝ

/-- This proposition spells out the physical mass readings, elapsed-time
supremum and conditioning sigma-field. The extra integrability clauses
ensure the conditional expectations are on their integrable branches. -/
def PhysicalStep {Ω : Type v} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (Y : Paths.Process Ω) (J : Set ℝ)
    (R t k d ε θ : ℝ) (n : ℕ) : Prop :=
  let r := fun i : ℕ => t * ((2:ℝ)⁻¹)^i
  let A := fun i => J + Ioo (-(4 * R * Real.sqrt (r i))) (4 * R * Real.sqrt (r i))
  let M := fun i w => gapPair (Y (t-r i).toNNReal w) (r i) (A i)
  let B := ε * t^(k+1/2) * (2:ℝ)^(-(n:ℝ)/d)
  let H := fun (s : ℝ) w => gapPair (Y (t-r n+s).toNNReal w) (r n-s) (A n)
  let C : Set Ω := {w | B ≤ sSup ((fun s => H s w) '' Icc 0 (r n/2))}
  let G := F (t-r n).toNNReal
  MeasurableSet[F (t-r (n+1)).toNNReal] C ∧
  Integrable (C.indicator (fun _ => (1:ℝ))) P ∧
  Integrable (Cᶜ.indicator (M (n+1))) P ∧ Integrable (endRead Y t J) P ∧
  (P[C.indicator (fun _ => (1:ℝ)) | G] ≤ᵐ[P] fun w => M n w / B) ∧
  (P[Cᶜ.indicator (M (n+1)) | G] ≤ᵐ[P] fun w => θ * M n w) ∧
  P[(fun w => (Y t.toNNReal w).toMeasure.real J) | G] ≤ᵐ[P] M n

/-- Full physical statement on arbitrary input paths. All constants are
chosen before the probability space, finite start, time, interval or step. -/
theorem interval_survival_step_original {α γ : ℝ}
    (ha : 1 < α ∧ α ≤ 2) (hg : 1 / α ≤ γ ∧ γ < 1) :
    ∃ R ε θ : ℝ, 4 ≤ R ∧ 0 < ε ∧ 0 < θ ∧ θ < (2:ℝ)^(-1/(α-α*γ)) ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        {μ : FM} {Y : Paths.Process Ω}, GivenPower P F μ Y α γ →
        ∀ t : ℝ, 0 < t → ∀ J : Set ℝ, J.Nonempty → J.OrdConnected →
          (∀ x ∈ J, ∀ y ∈ J, |x-y| ≤ Real.sqrt t) → ∀ n : ℕ,
          PhysicalStep P F Y J R t (powerIndex α γ) (α-α*γ) ε θ n := by
  obtain ⟨R,ε,θ,hr,he,htheta,hsmall,step⟩ := interval_survival_step_literal.{v} ha hg
  refine ⟨R,ε,θ,hr,he,htheta,hsmall,?_⟩
  intro Ω m P pr F ic rc μ Y h t ht J ne ord width n
  obtain ⟨u,K,sol⟩ := givenPower_iff.mp h
  obtain ⟨me,one,two,three⟩ := step sol t ht J ne ord (width_iff.mpr width) n
  have ms := F.le _ _ me
  have hM : amount Y J R t = fun i w =>
      gapPair (Y (pastTime t i).toNNReal w) (remTime t i) (stageSet J R t i) :=
    funext fun i => funext fun w => amount_eq Y J R t i w
  have hi : Integrable (amount Y J R t (n+1)) P :=
    h.readings.1.current _ _ (past_bounds ht (n+1)).1 (past_bounds ht (n+1)).2 _ (stage_meas ..)
  rw [hM] at hi one two three
  exact ⟨me,(integrable_const (1:ℝ)).indicator ms,hi.indicator ms.compl,
    h.readings.1.terminal t ht J ord.measurableSet,one,two,three⟩

end SHEUnified.Group19
end

#check @SHEUnified.Group19.PhysicalStep
#print axioms SHEUnified.Group19.PhysicalStep
#check @SHEUnified.Group19.interval_survival_step_original
#print axioms SHEUnified.Group19.interval_survival_step_original
