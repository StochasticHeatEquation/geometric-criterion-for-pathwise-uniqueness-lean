import Unified.MildDynamic
import Unified.MildKernelLimit
import Unified.HeatStart
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Mild
open Unified.Gaussian
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {T : ℝ≥0} {X : Paths.Process Ω}
variable {φ ψ : Family} {C : ℝ} {J : Test → Ω → ℝ} {a b c : ℝ≥0}

open Unified.MildKernel Unified.HeatStart
variable {μ : FiniteMeasure ℝ} {r : ℝ}

theorem Operator.smoothed (op : Operator P X T J)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hi : ∀ᵐ ω ∂P, X 0 ω = μ) (h : (T:ℝ) < r) (y : ℝ) :
    ∀ᵐ ω ∂P, evolve (X T ω) (r - T) y = evolve μ r y +
      J (onTime T (MildKernel.φ r y)) ω := by
  obtain ⟨C,hC⟩ := regular h y
  obtain ⟨k,hk,hj⟩ := (operator_limit h y op).exists_seq_tendsto_ae
  filter_upwards [hc,hi,hj,ae_all_iff.mpr fun R => op.dynamic (hC R) hc] with ω hy h0 hw he
  have hl := (pair_cut_tendsto h y (X T ω) (time_mem le_rfl)).comp hk.tendsto_atTop
  have hr := ((pair_cut_tendsto h y (X 0 ω) (time_mem (show (0:ℝ≥0) ≤ T from bot_le))).add
    (rate_zero h y hy (fun R => (he R).1))).comp hk.tendsto_atTop
  have hh := tendsto_nhds_unique hl ((hr.add hw).congr' (Eventually.of_forall
    (fun n => (he (k n)).2.symm)))
  rw [add_zero,h0,NNReal.coe_zero] at hh
  simpa only [pair,MildKernel.φ,sub_zero,evolve] using hh

end Unified.Mild
