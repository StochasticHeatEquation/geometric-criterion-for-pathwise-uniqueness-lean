import Unified.Local16.UniformClockRootScheme

/- Backwards testing on the original process. The value at the cut
   belongs to Y_r, so the new noise interval is strictly open at r. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction Unified.Conv
namespace Unified.Theory15.AfterCut
open Mild Gaussian
open Local16.ClockRoot

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {a : ℝ}
    {r T : ℝ≥0} {J : Test → Ω → ℝ}

def after (r : ℝ≥0) (f : Test) : Test :=
  (Prod.fst ⁻¹' Ioi r).indicator f

theorem good_after {f : Test} (h : Good f) (r : ℝ≥0) : Good (after r f) := by
  obtain ⟨hm,B,hb⟩ := h
  exact ⟨hm.indicator (measurableSet_Ioi.preimage measurable_fst), B, fun z =>
    (norm_indicator_le_norm_self _ _).trans (hb z)⟩

theorem split_backward (hr : r ≤ T) (s : ℝ) (f : ℝ →ᵇ ℝ) :
    backward r s f + after r (backward T s f) = backward T s f := by
  ext z
  by_cases hz : r < z.1
  · simp [after,backward,onTime,hz,not_le_of_gt hz]
  · have hh := le_of_not_gt hz
    simp [after,backward,onTime,hz,indicator,hh,hh.trans hr]

/-- Deterministic subinterval version, before integrating in time.
    Both terms are tested with the same operator on the same filtration. -/
theorem terminal (op : Operator P X T J)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hi : ∀ᵐ ω ∂P, X 0 ω = μ) (hr : r ≤ T) (f : ℝ →ᵇ ℝ) (hf : Integrable f) :
    ∀ᵐ ω ∂P, pair (X T ω) f = pair (X r ω) (heat f (T-r)) +
      J (after r (backward T T f)) ω := by
  have hs : ∀ᵐ ω ∂P, pair (X r ω) (heat f (T-r)) =
      pair μ (heat f T) + J (backward r T f) ω := by
    rcases hr.eq_or_lt with e | h
    · subst r
      simpa only [sub_self, show heat f 0 = f from funext (heat_zero f)]
        using op.terminal hc hi f hf
    exact (op.restrict h.le).smoothed_average hc hi (NNReal.coe_lt_coe.mpr h) f hf
  have h := op.add (backward_good r T f) (good_after (backward_good T T f) r)
  rw [split_backward hr] at h
  filter_upwards [op.terminal hc hi f hf,hs,h] with ω hw he hx
  rw [hw,he,hx,Pi.add_apply,add_assoc]

def shifted (r : ℝ≥0) (G : Source) (s : ℝ) : ℝ → ℝ :=
  heat (G.slice s) (s-r)

theorem shifted_bound (r : ℝ≥0) (G : Source) (s x : ℝ) :
    ‖shifted r G s x‖ ≤ G.B := (heat_bound _ _ _).trans (G.slice_bound s)

theorem shifted_cont (r : ℝ≥0) (G : Source) :
    Continuous (Function.uncurry (shifted r G)) := by
  rw [continuous_iff_continuousAt]
  intro p
  refine continuousAt_of_dominated
    (F := fun p : ℝ × ℝ => fun z => G.g (p.1,Real.sqrt (p.1-r) * z + p.2))
    (bound := fun _ => G.B)
    (.of_forall fun p => (G.cont.comp (by fun_prop)).aestronglyMeasurable)
    (.of_forall fun p => ae_of_all _ fun _ => G.bound p.1 _) (integrable_const _) ?_
  filter_upwards with z
  exact (G.cont.comp (continuous_fst.prodMk (by fun_prop))).continuousAt

theorem pair_cont (r : ℝ≥0) (G : Source) (ν : FiniteMeasure ℝ) :
    Continuous (fun s => pair ν (shifted r G s)) := by
  rw [continuous_iff_continuousAt]
  intro s
  refine continuousAt_of_dominated (F := shifted r G) (bound := fun _ => G.B)
    (.of_forall fun t => ((shifted_cont r G).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (.of_forall fun t => ae_of_all _ (shifted_bound r G t)) (integrable_const _) ?_
  filter_upwards with x
  exact (G.eval_heat (fun t => t-r) (by fun_prop) x).continuousAt

theorem after_right (r : ℝ≥0) (G : Source) (z : ℝ≥0 × ℝ)
    (s : ℝ) (hs : s ∈ Ioc (0:ℝ) T) :
    ContinuousWithinAt (fun t => after r (G.kernel t) z) (Ici s) s := by
  by_cases hz : r < z.1
  · simpa [after,hz] using G.kernel_right z s hs
  · simp [after,hz]
    exact continuousWithinAt_const

theorem after_average (r T : ℝ≥0) (G : Source) :
    (fun z => ∫ s in Ioc (0:ℝ) T, after r (G.kernel s) z) =
      after r (G.potential T) := by
  ext z
  by_cases hz : r < z.1 <;> simp [after,Source.potential,hz]

end Unified.Theory15.AfterCut
