import Unified.RegularEndpointMoment
import Unified.RegularEndpointLimit

/-! Uniform spatial increment estimates for heat regularizations imply that
the underlying random finite measure has a continuous density almost surely.
The argument does not choose a measurable subsequence of profiles. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.HeatStart Endpoint

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → FiniteMeasure ℝ}
    {q β : ℝ} {C : ℝ≥0∞}

/-- It suffices to have the estimates at the countable lags 1/(j+1). -/
theorem regular_of_grid_increments (hy : Measurable Y)
    (hq : 0 < q) (hb : 1 < β) (hC : C ≠ ∞)
    (h : ∀ (x z : ℝ) (j : ℕ), |x-z| ≤ 1 →
      (∫⁻ ω, ENNReal.ofReal |evolve (Y ω) (lag j) x - evolve (Y ω) (lag j) z| ^ q ∂P) ≤
        C * ENNReal.ofReal |x-z| ^ β) :
    ∀ᵐ ω ∂P, Y ω ∈ regularMeasures := by
  obtain ⟨ρ,hr,hr',ha⟩ := ratio_choice hq hb
  let a := ratio q β ρ
  have hf := fee_finite hC (show 0 ≤ a by unfold a ratio; positivity) ha
  rw [ae_iff]
  apply le_bot_iff.mp
  refine ge_of_tendsto (ENNReal.tendsto_sum_nat_add _ hf) (Eventually.of_forall fun N => ?_)
  let A (j : ℕ) := {ω | ¬ Controlled ρ N (evolve (Y ω) (lag j))}
  have hu (j : ℕ) : P (A j) ≤ ∑' k, fee C a (k+N) := by
    let B (n : ℕ) := {ω | ∃ k ∈ edges n, ρ^n < |evolve (Y ω) (lag j) (grid n k) -
      evolve (Y ω) (lag j) (grid n (k+1))|}
    have hs : A j ⊆ ⋃ k, B (k+N) := by
      intro ω hw
      by_contra hn
      apply hw
      intro n hN i hi
      exact le_of_not_gt fun hh => hn (mem_iUnion.mpr
        ⟨n-N,by rw [Nat.sub_add_cancel hN]; exact ⟨i,hi,hh⟩⟩)
    exact (measure_mono hs).trans ((measure_iUnion_le _).trans (tsum_le_tsum fun k =>
      level_bound hy hq hb hr (lag_mem j).1 (k+N) (fun x z => h x z j)))
  let D (m : ℕ) := {ω | ∀ j ≥ m, ω ∈ A j}
  have hm : Monotone D := fun _ _ hmn _ hw j hj => hw j (hmn.trans hj)
  have hs : {ω | Y ω ∉ regularMeasures} ⊆ ⋃ m, D m := by
    intro ω hw
    have hx : ∀ᶠ j in atTop, ω ∈ A j := by
      by_contra hn
      exact hw (regular_of_frequent (Y ω) (N:=N) hr hr' hn)
    exact mem_iUnion.mpr (eventually_atTop.mp hx)
  apply (measure_mono hs).trans
  rw [hm.measure_iUnion]
  exact iSup_le fun m =>
    (measure_mono (show D m ⊆ A m from fun _ hw => hw m le_rfl)).trans (hu m)

/-- A localized endpoint criterion. The measure P may be a restriction to
an event. No common mass bound or moment at a base point is needed. -/
theorem regular_of_increments (hy : Measurable Y)
    (hq : 0 < q) (hb : 1 < β) (hC : C ≠ ∞)
    (h : ∀ (x z ε : ℝ), |x-z| ≤ 1 → ε ∈ Ioc (0:ℝ) 1 →
      (∫⁻ ω, ENNReal.ofReal |evolve (Y ω) ε x - evolve (Y ω) ε z| ^ q ∂P) ≤
        C * ENNReal.ofReal |x-z| ^ β) :
    ∀ᵐ ω ∂P, Y ω ∈ regularMeasures :=
  regular_of_grid_increments hy hq hb hC fun x z j hx => h x z _ hx (lag_mem j)

end Unified.Shift
