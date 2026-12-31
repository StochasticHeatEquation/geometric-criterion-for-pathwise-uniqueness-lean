import Unified.Laplace30.SampledRows
import Unified.Laplace30.FiniteEarlier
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

variable {ι : Type*} [Countable ι] {H : ℝ≥0}

def priorMean (P : Measure Ω) (g : ℝ →ᵇ ℝ) (Z : Paths.Process Ω) (s : ℝ) :=
  ∫ ω, payoff g (prior Z s ω) ∂P

theorem payoff_cont (g : ℝ →ᵇ ℝ) : Continuous (payoff g) := by
  have ho : Continuous (obs g) :=
    FiniteMeasure.continuous_iff_forall_continuous_integral.mp continuous_id g
  exact Real.continuous_exp.comp ho.neg

theorem payoff_norm (hg : ∀ x, 0 ≤ g x) (μ : State) : ‖payoff g μ‖ ≤ 1 := by
  rw [payoff,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hg))

theorem prior_convergence {s : ℝ} {r : ℕ → ℕ}
    (e : DualOrder.GridEvolution P b γ H Y) (hs : s ∈ Ioo 0 (H:ℝ)) (hg : ∀ x, 0 ≤ g x)
    (lim : ∀ᵐ ω ∂P, Tendsto (fun n => observe g (readAt Y μ (r n) s ω))
        atTop (𝓝 (observe g (prior Z s ω)))) :
    AEStronglyMeasurable (fun ω => payoff g (prior Z s ω)) P ∧
      Tendsto (fun n => gridAverage P Y g s (r n) μ) atTop (𝓝 (priorMean P g Z s)) := by
  have m (k : ℕ) : Measurable (fun ω => payoff g (readAt Y μ k s ω)) := by
    have hh := ((e k).law _ (DualOrder.start_nonneg k μ)).obs s ⟨hs.1.le,hs.2.le⟩
    have hm : Measurable (fun ω => DualOrder.vector k (Y k (DualOrder.start k μ) s ω)) :=
      measurable_pi_iff.mpr fun i => (measurable_pi_apply i.val).comp hh
    exact ((payoff_cont g).comp (continuous_cell (Nat.succ_pos (k+1)))).measurable.comp hm
  have hv : ∀ᵐ ω ∂P, Tendsto (fun n => payoff g (readAt Y μ (r n) s ω))
        atTop (𝓝 (payoff g (prior Z s ω))) :=
    lim.mono fun _ h => (Real.continuous_exp.tendsto _).comp h.neg
  have ma := aemeasurable_of_tendsto_metrizable_ae' (fun n => (m (r n)).aemeasurable) hv
  exact ⟨ma.aestronglyMeasurable,tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => (m (r n)).aestronglyMeasurable) (integrable_const _)
    (fun _ => ae_of_all _ fun _ => payoff_norm hg _) hv⟩

theorem prior_law {r : ℕ → ℝ}
    (ht : Tendsto r atTop (𝓝[>] (T:ℝ))) (hg : ∀ x, 0 ≤ g x)
    (h : SchemePath d B.scheme γ μ Z v)
    (hm : ∀ n, AEStronglyMeasurable (fun ω => payoff g (prior Z (r n) ω)) P) :
    Tendsto (fun n => priorMean P g Z (r n)) atTop (𝓝 (∫ ω, payoff g (Z T ω) ∂P)) :=
  tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) hm (integrable_const _)
    (fun _ => ae_of_all _ fun _ => payoff_norm hg _)
    (prior_after (scheme_data h) ht (payoff_cont g))

end Unified.Laplace30.MarkedGrid
