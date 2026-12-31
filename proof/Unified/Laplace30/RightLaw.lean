import Unified.Laplace30.MarkedClosed
open MeasureTheory Filter Set SheTheorem
open Unified.Theory12 Unified.Theory12.DC30
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.MarkedGrid
universe u
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {K : Terminal} {Y : DualOrder.GridFamily Ω}
    {U : State → Paths.Process Ω} {d : ClockRoot.Driver P F α} {B : Strong.Fixed α}
    {g : ℝ →ᵇ ℝ} {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    {b : Strong.Fixed a.val} {μ : State} {Z : Paths.Process Ω} {v : Paths.Field Ω}
local instance : BorelSpace State := Theory15.stateBorel

variable {ok : RootAux.Admissible a.val γ} {H : ℝ≥0}

theorem right_law (h : SchemePath d B.scheme γ μ Z v) {r : ℕ → ℝ}
    (ht : Tendsto r atTop (𝓝[>] (T:ℝ))) (hg : ∀ x, 0 ≤ g x) :
    Tendsto (fun n => ∫ ω, payoff g (Z (r n).toNNReal ω) ∂P) atTop
      (𝓝 (∫ ω, payoff g (Z T ω) ∂P)) := by
  have hr : Tendsto (fun n => (r n).toNNReal) atTop (𝓝[>] T) := by
    obtain ⟨he,hl⟩ := tendsto_nhdsWithin_iff.mp ht
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [Function.comp_def,Real.toNNReal_coe] using (continuous_real_toNNReal.tendsto _).comp he
    · filter_upwards [hl] with n hn
      have h' : (T:ℝ) < r n := hn
      change T < (r n).toNNReal
      simpa only [Real.toNNReal_coe] using
        (Real.toNNReal_lt_toNNReal_iff (T.coe_nonneg.trans_lt h')).mpr h'
  have hm (t : ℝ≥0) : Measurable (fun ω => payoff g (Z t ω)) :=
    (payoff_cont g).measurable.comp (((scheme_data h).adapted t).mono (F.le t) le_rfl)
  refine tendsto_integral_of_dominated_convergence (fun _ : Ω => (1:ℝ))
    (fun n => (hm _).aestronglyMeasurable) (integrable_const _)
    (fun _ => ae_of_all _ fun _ => payoff_norm hg _) ?_
  filter_upwards [(scheme_data h).cadlag] with ω hω
  exact ((payoff_cont g).tendsto _).comp ((hω.isRightContinuous T).tendsto.comp hr)

end Unified.Laplace30.MarkedGrid
