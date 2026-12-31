import Unified.LipMildOperator
import Unified.RenewDual

/-! Bounded tests, backward heat identities and spacetime duality. The
amplitude occurs only inside the stochastic integral. -/
open MeasureTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple
open Gaussian Stable Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {b : ℝ → ℝ → ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {a : Index} {D : MarkedPRM a P F}

open Unified.Mild Unified.HeatStart Unified.MildKernel
open scoped BoundedContinuousFunction

namespace JumpEquation
open Unified.Gaussian


theorem duality (h : JumpEquation D b μ X u)
    (hb : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) (T : ℝ≥0) (G : Source) :
    ∃ I, Compensated D (timeMarkField 1 (amp b u) (G.potential T)) I ∧
      ∀ᵐ ω ∂P, IntegrableOn (G.observe u ω) (Ioc (0:ℝ) T) ∧
        (∫ s in Ioc (0:ℝ) T, G.observe u ω s) = pair μ (G.start T) +
        I T ω := by
  obtain ⟨J,op,hJ⟩ := h.operator hb hn T
  obtain ⟨hg,he⟩ := random_duality op (path_random h.paths) G
  obtain ⟨i,j,hij⟩ := hJ (G.potential T) hg
  refine ⟨i,j,?_⟩
  filter_upwards [he,hij] with ω hw hj
  rw [← hj]
  exact hw

theorem terminal (h : JumpEquation D b μ X u)
    (hb : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) (T : ℝ≥0) (f : ℝ →ᵇ ℝ) (hf : Integrable f) :
    ∃ I, Compensated D (timeMarkField 1 (amp b u) (backward T T f)) I ∧
      ∀ᵐ ω ∂P, pair (X T ω) f = pair μ (heat f T) +
        I T ω := by
  obtain ⟨J,op,hJ⟩ := h.operator hb hn T
  have he := random_terminal op (path_random h.paths) f hf
  obtain ⟨i,j,hij⟩ := hJ (backward T T f) (backward_good T T f)
  refine ⟨i,j,?_⟩
  filter_upwards [he,hij] with ω hw hj
  rw [← hj]
  exact hw

theorem smoothed (h : JumpEquation D b μ X u)
    (hb : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) (T : ℝ≥0) {r : ℝ} (hr : (T:ℝ) < r) (y : ℝ) :
    ∃ I, Compensated D (timeMarkField 1 (amp b u) (onTime T (MildKernel.φ r y))) I ∧
      ∀ᵐ ω ∂P, evolve (X T ω) (r - T) y = evolve μ r y +
        I T ω := by
  obtain ⟨J,op,hJ⟩ := h.operator hb hn T
  have he := random_smoothed op (path_random h.paths) hr y
  obtain ⟨i,j,hij⟩ := hJ (onTime T (MildKernel.φ r y)) (good_onTime hr y)
  refine ⟨i,j,?_⟩
  filter_upwards [he,hij] with ω hw hj
  rw [← hj]
  exact hw

end JumpEquation

namespace WhiteEquation


theorem duality (h : WhiteEquation W b μ X u)
    (hb : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) (T : ℝ≥0) (G : Source) :
    ∃ (hH : PredictableField F (integrand 1 (amp b u) (G.potential T)))
      (hL : LocallySquareIntegrable P (integrand 1 (amp b u) (G.potential T))),
      ∀ᵐ ω ∂P, IntegrableOn (G.observe u ω) (Ioc (0:ℝ) T) ∧
        (∫ s in Ioc (0:ℝ) T, G.observe u ω s) = pair μ (G.start T) +
        Real.sqrt 2 * localIntegral W hH hL T ω := by
  obtain ⟨J,op,hJ⟩ := h.operator hb hn T
  obtain ⟨hg,he⟩ := random_duality op (path_random h.paths) G
  obtain ⟨i,j,hij⟩ := hJ (G.potential T) hg
  refine ⟨i,j,?_⟩
  filter_upwards [he,hij] with ω hw hj
  rw [← hj]
  exact hw

theorem terminal (h : WhiteEquation W b μ X u)
    (hb : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) (T : ℝ≥0) (f : ℝ →ᵇ ℝ) (hf : Integrable f) :
    ∃ (hH : PredictableField F (integrand 1 (amp b u) (backward T T f)))
      (hL : LocallySquareIntegrable P (integrand 1 (amp b u) (backward T T f))),
      ∀ᵐ ω ∂P, pair (X T ω) f = pair μ (heat f T) +
        Real.sqrt 2 * localIntegral W hH hL T ω := by
  obtain ⟨J,op,hJ⟩ := h.operator hb hn T
  have he := random_terminal op (path_random h.paths) f hf
  obtain ⟨i,j,hij⟩ := hJ (backward T T f) (backward_good T T f)
  refine ⟨i,j,?_⟩
  filter_upwards [he,hij] with ω hw hj
  rw [← hj]
  exact hw

theorem smoothed (h : WhiteEquation W b μ X u)
    (hb : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) (T : ℝ≥0) {r : ℝ} (hr : (T:ℝ) < r) (y : ℝ) :
    ∃ (hH : PredictableField F (integrand 1 (amp b u) (onTime T (MildKernel.φ r y))))
      (hL : LocallySquareIntegrable P (integrand 1 (amp b u) (onTime T (MildKernel.φ r y)))),
      ∀ᵐ ω ∂P, evolve (X T ω) (r - T) y = evolve μ r y +
        Real.sqrt 2 * localIntegral W hH hL T ω := by
  obtain ⟨J,op,hJ⟩ := h.operator hb hn T
  have he := random_smoothed op (path_random h.paths) hr y
  obtain ⟨i,j,hij⟩ := hJ (onTime T (MildKernel.φ r y)) (good_onTime hr y)
  refine ⟨i,j,?_⟩
  filter_upwards [he,hij] with ω hw hj
  rw [← hj]
  exact hw

end WhiteEquation

end Unified.Couple
