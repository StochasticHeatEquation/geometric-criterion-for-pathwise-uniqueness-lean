import Unified.DotTakeover.Survival.G19BPower
import Unified.DotTakeover.Survival.G19CSup

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open Unified.Local18 Unified.Shift Unified.Shift.Endpoint Unified.Resolve
open Unified.Resolve.Untilt Unified.Resolve.Occup
open scoped NNReal ENNReal Topology BoundedContinuousFunction Pointwise

noncomputable section
namespace SHEUnified.Group19
universe v
local notation "FM" => FiniteMeasure ℝ

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}
    {p : Parameters} {f : Probe} {t r R k l d C : ℝ} {n : ℕ} {J A : Set ℝ}

open Unified.Local17.Physical

open Unified.Theory03 Unified.Theory03.Forward

def elapsedHeat (X : Paths.Process Ω) (J : Set ℝ) (R t : ℝ) (n : ℕ) (s : ℝ) (w : Ω) :=
  gapPair (X (t-remTime t n+s).toNNReal w) (remTime t n-s) (stageSet J R t n)

def originalEvent (X : Paths.Process Ω) (J : Set ℝ) (R t k d ε : ℝ) (n : ℕ) :=
  elapsedSup (elapsedHeat X J R t n) (remTime t n) (ε * t^(k+1/2) * (2:ℝ)^(-(n:ℝ)/d))

theorem original_event_eq (path : ∀ᵐ w ∂P, IsCadlag (fun s => X s w))
    (ht : 0 < t) (J : Set ℝ) (R k d j C : ℝ) (n : ℕ) :
    ∀ᵐ w ∂P, w ∈ originalEvent X J R t k d (barrierStart d j C) n ↔
      w ∈ stageExit X J R t k d j C n := by
  unfold originalEvent
  rw [← level_formula]
  refine elapsed_eq (t := t) path (rem_pos ht n) ?_
    (crossing_elapsed X t (remTime t n) (stageSet J R t n) (level t k d j C n))
  intro s hs w
  have pos : 0 < remTime t n - s := by linarith [hs.2,rem_pos ht n]
  exact averaged_mass_upper (power_heat_integrable (X (t-remTime t n+s).toNNReal w)
    pos (stageSet J R t n)) (fun y => (kernel_window_bound _ pos y).2)

/-- The middle inequality with the actual closed-interval supremum.
    The two constants, the window size and the decay factor are selected
    before the probability space and before all data of the solution. -/
theorem interval_survival_second_sup {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1) :
    let d := α-α*γ
    ∃ R ε θ : ℝ, 4 ≤ R ∧ 0 < ε ∧ 0 < θ ∧ θ < (2:ℝ)^(-1/d) ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω} {K : Local17.Physical.Law},
        Theory15.BoundaryPower P F μ X u K α γ →
        ∀ t : ℝ, 0 < t → ∀ J : Set ℝ, J.Nonempty → J.OrdConnected → shortWidth J t →
          ∀ n : ℕ,
            let U := originalEvent X J R t (powerIndex α γ) d ε n
            let M := amount X J R t
            P[Uᶜ.indicator (M (n+1)) | F (pastTime t n).toNNReal] ≤ᵐ[P] fun w => θ * M n w := by
  obtain ⟨R,C,hr,_,he,hθ,ltθ,step⟩ := interval_survival_step_all.{v} ha hg
  refine ⟨R,barrierStart (α-α*γ) (α*γ) C,6*smallFee (α-α*γ),hr,he,hθ,ltθ,?_⟩
  intro Ω m P pr F ic rc μ X u K sol t ht J ne ord wd n
  have eq := original_event_eq (power_readings sol).2 ht J R (powerIndex α γ)
    (α-α*γ) (α*γ) C n
  exact elapsed_conditional eq (amount X J R t (n+1)) (step sol t ht J ne ord wd n).2.1

end SHEUnified.Group19
end

#check @SHEUnified.Group19.elapsedHeat
#print axioms SHEUnified.Group19.elapsedHeat
#check @SHEUnified.Group19.originalEvent
#print axioms SHEUnified.Group19.originalEvent
#check @SHEUnified.Group19.original_event_eq
#print axioms SHEUnified.Group19.original_event_eq
#check @SHEUnified.Group19.interval_survival_second_sup
#print axioms SHEUnified.Group19.interval_survival_second_sup
