import Unified.RenewClock
import Unified.RenewJumpOperator
import Unified.RenewWhiteOperator
import Unified.RenewDual

/-! Random-start backward heat tests and space-time duality on the
original stochastic integrators. -/
open MeasureTheory Set Filter Topology SheTheorem Unified.Mild Unified.HeatStart Unified.MildKernel
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Shift
open Unified.Gaussian Unified.Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {γ : ℝ} {ξ : Ω → FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}

namespace JumpEvolution
open Unified.Gaussian
variable {a : Index} {D : MarkedPRM a P F}

theorem duality (h : JumpEvolution D γ ξ X u) (T : ℝ≥0) (G : Source) :
    ∃ I, Compensated D (timeMarkField γ u (G.potential T)) I ∧
      ∀ᵐ ω ∂P, IntegrableOn (G.observe u ω) (Ioc (0:ℝ) T) ∧
        (∫ s in Ioc (0:ℝ) T, G.observe u ω s) = pair (ξ ω) (G.start T) +
        I T ω := by
  obtain ⟨J,op,hJ⟩ := h.operator h.global_clock T
  obtain ⟨hg,he⟩ := random_duality op h.paths G
  obtain ⟨i,j,hij⟩ := hJ (G.potential T) hg
  refine ⟨i,j,?_⟩
  filter_upwards [he,hij] with ω hw hj
  rw [← hj]
  exact hw

theorem terminal (h : JumpEvolution D γ ξ X u) (T : ℝ≥0) (f : ℝ →ᵇ ℝ) (hf : Integrable f) :
    ∃ I, Compensated D (timeMarkField γ u (backward T T f)) I ∧
      ∀ᵐ ω ∂P, pair (X T ω) f = pair (ξ ω) (heat f T) +
        I T ω := by
  obtain ⟨J,op,hJ⟩ := h.operator h.global_clock T
  have he := random_terminal op h.paths f hf
  obtain ⟨i,j,hij⟩ := hJ (backward T T f) (backward_good T T f)
  refine ⟨i,j,?_⟩
  filter_upwards [he,hij] with ω hw hj
  rw [← hj]
  exact hw

theorem smoothed (h : JumpEvolution D γ ξ X u) (T : ℝ≥0) {r : ℝ} (hr : (T:ℝ) < r) (y : ℝ) :
    ∃ I, Compensated D (timeMarkField γ u (onTime T (MildKernel.φ r y))) I ∧
      ∀ᵐ ω ∂P, evolve (X T ω) (r - T) y = evolve (ξ ω) r y +
        I T ω := by
  obtain ⟨J,op,hJ⟩ := h.operator h.global_clock T
  have he := random_smoothed op h.paths hr y
  obtain ⟨i,j,hij⟩ := hJ (onTime T (MildKernel.φ r y)) (good_onTime hr y)
  refine ⟨i,j,?_⟩
  filter_upwards [he,hij] with ω hw hj
  rw [← hj]
  exact hw

end JumpEvolution

namespace WhiteEvolution
variable {W : WhiteNoise P F}

theorem duality (h : WhiteEvolution W γ ξ X u) (T : ℝ≥0) (G : Source) :
    ∃ (hH : PredictableField F (integrand γ u (G.potential T)))
      (hL : LocallySquareIntegrable P (integrand γ u (G.potential T))),
      ∀ᵐ ω ∂P, IntegrableOn (G.observe u ω) (Ioc (0:ℝ) T) ∧
        (∫ s in Ioc (0:ℝ) T, G.observe u ω s) = pair (ξ ω) (G.start T) +
        Real.sqrt 2 * localIntegral W hH hL T ω := by
  obtain ⟨J,op,hJ⟩ := h.operator h.global_clock T
  obtain ⟨hg,he⟩ := random_duality op h.paths G
  obtain ⟨i,j,hij⟩ := hJ (G.potential T) hg
  refine ⟨i,j,?_⟩
  filter_upwards [he,hij] with ω hw hj
  rw [← hj]
  exact hw

theorem terminal (h : WhiteEvolution W γ ξ X u) (T : ℝ≥0) (f : ℝ →ᵇ ℝ) (hf : Integrable f) :
    ∃ (hH : PredictableField F (integrand γ u (backward T T f)))
      (hL : LocallySquareIntegrable P (integrand γ u (backward T T f))),
      ∀ᵐ ω ∂P, pair (X T ω) f = pair (ξ ω) (heat f T) +
        Real.sqrt 2 * localIntegral W hH hL T ω := by
  obtain ⟨J,op,hJ⟩ := h.operator h.global_clock T
  have he := random_terminal op h.paths f hf
  obtain ⟨i,j,hij⟩ := hJ (backward T T f) (backward_good T T f)
  refine ⟨i,j,?_⟩
  filter_upwards [he,hij] with ω hw hj
  rw [← hj]
  exact hw

theorem smoothed (h : WhiteEvolution W γ ξ X u) (T : ℝ≥0) {r : ℝ} (hr : (T:ℝ) < r) (y : ℝ) :
    ∃ (hH : PredictableField F (integrand γ u (onTime T (MildKernel.φ r y))))
      (hL : LocallySquareIntegrable P (integrand γ u (onTime T (MildKernel.φ r y)))),
      ∀ᵐ ω ∂P, evolve (X T ω) (r - T) y = evolve (ξ ω) r y +
        Real.sqrt 2 * localIntegral W hH hL T ω := by
  obtain ⟨J,op,hJ⟩ := h.operator h.global_clock T
  have he := random_smoothed op h.paths hr y
  obtain ⟨i,j,hij⟩ := hJ (onTime T (MildKernel.φ r y)) (good_onTime hr y)
  refine ⟨i,j,?_⟩
  filter_upwards [he,hij] with ω hw hj
  rw [← hj]
  exact hw

end WhiteEvolution

end Unified.Shift
