import Unified.MildRestart
import Unified.MildShiftPRMStops

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F F' : Filtration ℝ≥0 m} {a : Index} {D : MarkedPRM a P F}
    {E : MarkedPRM a P F'} {τ : Ω → ℝ≥0} {u v : ℕ → Ω × Point → ℝ}
    {I : ℝ≥0 → Ω → ℝ}

theorem delay_tail (ht : Measurable τ) :
    Tendsto (fun k : ℕ => P {ω | (k:ℝ≥0) < τ ω}) atTop (𝓝 0) := by
  let A (k : ℕ) := {ω | (k:ℝ≥0) < τ ω}
  have ha : Antitone A := fun i j h ω hw => lt_of_le_of_lt (show (i:ℝ≥0) ≤ j from Nat.cast_le.mpr h) (show (j:ℝ≥0) < τ ω from hw)
  have he : (⋂ k, A k) = ∅ := by
    ext ω
    obtain ⟨k,hk⟩ := exists_nat_gt (τ ω)
    exact iff_of_false (fun hw => hk.not_ge (le_of_lt (mem_iInter.mp hw k))) (notMem_empty _)
  have hl := tendsto_measure_iInter_atTop (μ:=P) (s:=A)
    (fun _ => (measurableSet_lt measurable_const ht).nullMeasurableSet) ha ⟨0,measure_ne_top _ _⟩
  rw [he,measure_empty] at hl
  exact hl

theorem translated_ucp (ht : Measurable τ) (hu : D.Converges u I)
    (he : ∀ n, ∀ᵐ ω ∂P, ∀ t, E.value (v n) t ω =
      D.value (u n) (τ ω + t) ω - D.value (u n) (τ ω) ω) :
    E.Converges v (fun t ω => I (τ ω + t) ω - I (τ ω) ω) := by
  intro T ε hε
  refine tendsto_order.mpr ⟨fun b hb => (not_lt_of_ge bot_le hb).elim, fun b hb => ?_⟩
  obtain ⟨k,hk⟩ := ((delay_tail (P:=P) ht).eventually (gt_mem_nhds hb)).exists
  have hlim := (tendsto_const_nhds (x:=P {ω | (k:ℝ≥0) < τ ω})).add
    (hu (k+T) (ε/2) (half_pos hε))
  rw [add_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hk)] with n hn
  refine lt_of_le_of_lt ((measure_mono_ae ?_).trans (measure_union_le _ _)) hn
  filter_upwards [he n] with ω hw hω
  obtain ⟨t,ht',ht''⟩ := hω
  rw [hw t,sub_sub_sub_comm] at ht''
  by_cases h : (k:ℝ≥0) < τ ω
  · exact Or.inl h
  have hτ := le_of_not_gt h
  right
  by_cases h1 : ε/2 < |D.value (u n) (τ ω+t) ω - I (τ ω+t) ω|
  · exact ⟨_,add_le_add hτ ht',h1⟩
  refine ⟨τ ω, hτ.trans (le_self_add), ?_⟩
  change ε/2 < |D.value (u n) (τ ω) ω - I (τ ω) ω|
  linarith [ht''.trans_le (abs_sub _ _)]
end Unified.Shift
