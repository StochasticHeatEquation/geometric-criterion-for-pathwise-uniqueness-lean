import L14Increment.Charge
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

variable {Ξ Λ : Type*} [MeasurableSpace Λ] [MeasurableSpace Ξ]
    {Q : Measure Λ} {W : Measure Ξ} {σ : ℕ → Λ → Ξ} {ρ : Λ → Ω}

omit [IsProbabilityMeasure P] in
theorem pull_set {A : Set Ω} {g : Ω → ℝ}
    (h : MeasurePreserving ρ Q P) (mg : Measurable g) (mA : MeasurableSet A) :
    (∫ y, A.indicator g (ρ y) ∂Q) = ∫ ω in A, g ω ∂P := by
  rw [← integral_map h.measurable.aemeasurable (mg.indicator mA).aestronglyMeasurable,
    h.map_eq,integral_indicator mA]

omit [IsProbabilityMeasure P] in
theorem transfer [IsProbabilityMeasure Q] {A : Set Ω} {B : ℕ → Set Ξ}
    {g : Ω → ℝ} {v : ℕ → Ξ → ℝ} (hρ : MeasurePreserving ρ Q P)
    (hσ : ∀ n, MeasurePreserving (σ n) Q W) (mA : MeasurableSet A)
    (mB : ∀ n, MeasurableSet (B n)) (mg : Measurable g) (mv : ∀ n, Measurable (v n))
    (bd : ∀ n, ∀ᵐ z ∂W, ‖v n z‖ ≤ 1)
    (ev : ∀ᵐ y ∂Q, ∀ᶠ n in atTop, σ n y ∈ B n ↔ ρ y ∈ A)
    (lim : ∀ᵐ y ∂Q, Tendsto (fun n => v n (σ n y)) atTop (𝓝 (g (ρ y)))) :
    Tendsto (fun n => ∫ ω in B n, v n ω ∂W) atTop (𝓝 (∫ ω in A, g ω ∂P)) := by
  have e : (fun n => ∫ ω in B n, v n ω ∂W) =
      (fun n => ∫ y, (B n).indicator (v n) (σ n y) ∂Q) :=
    funext fun n => (pull_set (hσ n) (mv n) (mB n)).symm
  rw [e,← pull_set hρ mg mA]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (((mv n).indicator (mB n)).comp (hσ n).measurable).aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro n
    filter_upwards [(hσ n).quasiMeasurePreserving.ae (bd n)] with y h
    by_cases a : σ n y ∈ B n
    · rwa [indicator_of_mem a]
    rw [indicator_of_notMem a,norm_zero]
    exact zero_le_one
  filter_upwards [ev,lim] with y e h
  by_cases a : ρ y ∈ A
  · rw [indicator_of_mem a]
    exact h.congr' (e.mono fun n p => (indicator_of_mem (p.mpr a) _).symm)
  rw [indicator_of_notMem a]
  exact tendsto_const_nhds.congr' (e.mono fun n p => (indicator_of_notMem (mt p.mp a) _).symm)

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.pull_set
#print axioms SHEUnified.L14Increment.transfer
