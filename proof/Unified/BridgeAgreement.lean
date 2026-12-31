import Unified.BridgeApprox
import Unified.BridgeFiniteIntegral
import Unified.BridgeMax

/-! Finite-window compensated sums and agreement of their uniform-in-probability
limits with the localized square-integrable construction at deterministic times. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace Unified.Stable
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} {g f : Ω × Point → ℝ}

theorem SimpleWindow.square (h : SimpleWindow a F g) : MemLp g 2 (P.prod (intensity a)) := by
  obtain ⟨_, hb⟩ := h.bounded
  obtain ⟨A, hs⟩ := h.support
  exact MarkedPRM.finite_memLp A h.pred hb hs

namespace MarkedPRM
variable (D : MarkedPRM a P F)

def value (g : Ω × Point → ℝ) (t : ℝ≥0) (ω : Ω) :=
  raw a (D.N ω) (fun q => g (ω,q)) t

theorem value_ae (h : SimpleWindow a F g) (t : ℝ≥0) :
    D.value g t =ᵐ[P] D.process h.pred h.square t := by
  obtain ⟨_, hb⟩ := h.bounded
  obtain ⟨A, hs⟩ := h.support
  exact (D.process_raw A h.pred hb hs h.square t).symm

theorem value_adapted [F.IsComplete P] (h : SimpleWindow a F g) :
    Adapted F (D.value g) := by
  intro t s hs
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P)
    (((D.process_martingale h.pred h.square).1 t).measurable hs)
  filter_upwards [D.value_ae h t] with ω hw
  simp only [mem_preimage, hw]

theorem value_cadlag (h : SimpleWindow a F g) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => D.value g t ω) := by
  obtain ⟨_, hb⟩ := h.bounded
  obtain ⟨A, hs⟩ := h.support
  exact D.raw_cadlag A h.pred hb hs

theorem value_sub (h : SimpleWindow a F g) (k : SimpleWindow a F f) :
    ∀ᵐ ω ∂P, ∀ t, D.value (g - f) t ω = D.value g t ω - D.value f t ω := by
  obtain ⟨_, hb⟩ := h.bounded
  obtain ⟨A, hs⟩ := h.support
  obtain ⟨_, kb⟩ := k.bounded
  obtain ⟨B, ks⟩ := k.support
  exact D.raw_sub A h.pred hb hs B k.pred kb ks

theorem value_agrees (h : MarkedPredictable F g) (L : Localization a P F g)
    {u : ℕ → Ω × Point → ℝ} (hu : Approx a F g u) {I : ℝ≥0 → Ω → ℝ}
    (hi : ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P {ω | ∃ t ≤ T, ε < |D.value (u n) t ω - I t ω|}) atTop (𝓝 0))
    (t : ℝ≥0) : I t =ᵐ[P] D.localized h L t := by
  refine D.agrees_localized h L (fun n => (hu.finite n).pred) (fun n => (hu.finite n).square)
    hu.dom hu.lim (fun s => ?_) t
  refine TendstoInMeasure.congr (fun n => D.value_ae (hu.finite n) s) EventuallyEq.rfl ?_
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hi s (ε/2) (half_pos hε)) (fun _ => zero_le) ?_
  intro n
  apply measure_mono
  intro ω hw
  refine ⟨s, le_rfl, (half_lt_self hε).trans_le ?_⟩
  simpa only [mem_ofPred_eq,Real.dist_eq] using hw

end MarkedPRM
end Unified.Stable
#print axioms Unified.Stable.MarkedPRM.value_ae
#print axioms Unified.Stable.MarkedPRM.value_adapted
#print axioms Unified.Stable.MarkedPRM.value_cadlag
#print axioms Unified.Stable.MarkedPRM.value_sub
#print axioms Unified.Stable.MarkedPRM.value_agrees
