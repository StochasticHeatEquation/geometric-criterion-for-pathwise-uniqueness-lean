import Unified.Gaussian

open MeasureTheory SheTheorem Set
open scoped NNReal

namespace Unified.Gaussian

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {γ : ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω}

/-- Subtract at two times on one event per test. This does not assert any
Markov property or construct a new probability space after the restart. -/
theorem Solution.increments (h : Solution W γ μ X u) (f : ℝ → ℝ) (hf : IsTest f) :
    let H := integrand γ u (fun p => f p.2)
    let hH : PredictableField F H :=
      predictable_integrand h.paths.predictable γ (hf.1.continuous.measurable.comp measurable_snd)
    ∃ hL : LocallySquareIntegrable P H, ∀ᵐ ω ∂P, ∀ a t : ℝ≥0, a ≤ t →
      IntegrableOn (drift X f ω) (Ioc (a : ℝ) (t : ℝ)) volume ∧
      pair (X t ω) f = pair (X a ω) f +
        (1/2 : ℝ) * (∫ s in Ioc (a : ℝ) (t : ℝ), drift X f ω s) +
        Real.sqrt 2 * (localIntegral W hH hL t ω - localIntegral W hH hL a ω) := by
  obtain ⟨_, hL, he⟩ := h.equation f hf
  refine ⟨hL, ?_⟩
  filter_upwards [he] with ω hw
  intro a t hat
  obtain ⟨_, _, ha, ea⟩ := hw a
  obtain ⟨_, _, ht, et⟩ := hw t
  have hsub := ht.mono_set (Ioc_subset_Ioc_left (show 0 ≤ (a : ℝ) from a.val_nonneg))
  refine ⟨hsub, ?_⟩
  have hu : Ioc (0 : ℝ) a ∪ Ioc (a : ℝ) t = Ioc 0 (t : ℝ) := by
    ext s
    have ha0 : 0 ≤ (a : ℝ) := a.val_nonneg
    have hat' : (a : ℝ) ≤ (t : ℝ) := hat
    simp only [mem_union, mem_Ioc]
    grind
  have hi := setIntegral_union (s := Ioc (0 : ℝ) a) (t := Ioc (a : ℝ) t)
    (disjoint_left.mpr (fun _ hx hy => not_lt_of_ge hx.2 hy.1))
    measurableSet_Ioc ha hsub
  rw [hu] at hi
  rw [et, ea, hi]
  ring

end Unified.Gaussian
