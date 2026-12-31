import Unified.HeatContinuity
import Unified.Window
import Unified.AbsorptionLimit

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Unified.Absorption

theorem loss_continuous {n M t : ℝ} {b : ℝ → ℝ → ℝ}
    (hm : Measurable (Function.uncurry b))
    (hb : ∀ r y, |b r y| ≤ (Icc (-n) n).indicator (fun _ => M) y)
    (ht : 0 < t) (x : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => loss b p.1 p.2) (t,x) := by
  have h := Window.square (t+1) hm (fun p => hb p.1 p.2)
  apply (HeatContinuity.continuousAt_potential h ht x).congr
  filter_upwards [(continuous_fst.tendsto (t,x)).eventually
    (Ioo_mem_nhds ht (by linarith : t < t+1))] with p hp
  exact Window.integral_eq hp.1 hp.2.le p.2 h

theorem Mild.continuous {A : Set ℝ} {n ξ γ c t : ℝ} {μ : FiniteMeasure ℝ}
    {w : ℝ → ℝ → ℝ} (h : Mild μ A n ξ γ c w)
    (ht : 0 < t) (x : ℝ) :
    ContinuousAt (Function.uncurry w) (t,x) := by
  have hl := loss_continuous (b := fun r z => cutoff A n ξ γ z (w r z))
    (n := n) (M := n^γ) ((measurable_cutoff h.support n ξ γ).comp (f := fun p : ℝ × ℝ => (p.2, w p.1 p.2))
      (measurable_snd.prodMk h.measurable))
    (fun r z => by
      have hb := cutoff_bounds A h.radius h.shift.le h.power.1 h.power.2 z (w r z)
      exact (abs_of_nonneg hb.1).trans_le hb.2) ht x
  apply ((HeatStart.joint_continuous μ ht x).sub (hl.const_mul c)).congr
  filter_upwards [(continuous_fst.tendsto (t,x)).eventually (lt_mem_nhds ht)] with p hp
  exact (h.equation _ hp p.2).symm
end Unified.Absorption
