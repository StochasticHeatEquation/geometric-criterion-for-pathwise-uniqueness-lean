import Unified.MildSpaceTime
import Unified.MildStable
import Unified.MildGaussianBase

open MeasureTheory Set Filter Topology SheTheorem Unified.Mild Unified.HeatStart Unified.MildKernel
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem Mild.Source.potential_eq (G : Source) (T v : ℝ≥0) (hv : 0 < v) (x : ℝ) :
    G.potential T (v,x) = ∫ s in Ioc (v:ℝ) T, heat (G.slice s) (s-v) x := by
  have he : (Ioc (v:ℝ) T) = Ioc (0:ℝ) T ∩ Ioi (v:ℝ) := by
    ext s
    simp only [mem_Ioc,mem_inter_iff,mem_Ioi]
    have : (0:ℝ) < v := hv
    constructor <;> rintro h <;> grind
  rw [he, ← setIntegral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (show ∀ᵐ s : ℝ ∂volume, s ≠ v from by simp [ae_iff])] with s hs hn
  have hh : v ≤ s.toNNReal ↔ (v:ℝ) < s := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs.1.le]
    exact ⟨fun h => h.lt_of_ne (Ne.symm hn),le_of_lt⟩
  simp [kernel,backward,onTime,hv,hh,indicator]

namespace Stable.LocalSolution
open Unified.Gaussian
variable {a : Index} {D : MarkedPRM a P F}

theorem duality (h : LocalSolution D γ μ X u) (T : ℝ≥0) (G : Source) :
    ∃ I, Compensated D (timeMarkField γ u (G.potential T)) I ∧
      ∀ᵐ ω ∂P, IntegrableOn (G.observe u ω) (Ioc (0:ℝ) T) ∧
        (∫ s in Ioc (0:ℝ) T, G.observe u ω s) = pair μ (G.start T) +
        I T ω := by
  obtain ⟨J,op,hJ⟩ := h.operator T
  obtain ⟨hg,he⟩ := op.duality h.paths G
  obtain ⟨i,j,hij⟩ := hJ (G.potential T) hg
  refine ⟨i,j,?_⟩
  filter_upwards [he,hij] with ω hw hj
  rw [← hj]
  exact hw

theorem terminal (h : LocalSolution D γ μ X u) (T : ℝ≥0) (f : ℝ →ᵇ ℝ) (hf : Integrable f) :
    ∃ I, Compensated D (timeMarkField γ u (backward T T f)) I ∧
      ∀ᵐ ω ∂P, pair (X T ω) f = pair μ (heat f T) +
        I T ω := by
  obtain ⟨J,op,hJ⟩ := h.operator T
  have he := op.terminal h.paths.cadlag h.paths.initial f hf
  obtain ⟨i,j,hij⟩ := hJ (backward T T f) (backward_good T T f)
  refine ⟨i,j,?_⟩
  filter_upwards [he,hij] with ω hw hj
  rw [← hj]
  exact hw

theorem smoothed (h : LocalSolution D γ μ X u) (T : ℝ≥0) {r : ℝ} (hr : (T:ℝ) < r) (y : ℝ) :
    ∃ I, Compensated D (timeMarkField γ u (onTime T (MildKernel.φ r y))) I ∧
      ∀ᵐ ω ∂P, evolve (X T ω) (r - T) y = evolve μ r y +
        I T ω := by
  obtain ⟨J,op,hJ⟩ := h.operator T
  have he := op.smoothed h.paths.cadlag h.paths.initial hr y
  obtain ⟨i,j,hij⟩ := hJ (onTime T (MildKernel.φ r y)) (good_onTime hr y)
  refine ⟨i,j,?_⟩
  filter_upwards [he,hij] with ω hw hj
  rw [← hj]
  exact hw

end Stable.LocalSolution

namespace Gaussian.Solution
variable {W : WhiteNoise P F}

theorem duality (h : Solution W γ μ X u) (T : ℝ≥0) (G : Source) :
    ∃ (hH : PredictableField F (integrand γ u (G.potential T)))
      (hL : LocallySquareIntegrable P (integrand γ u (G.potential T))),
      ∀ᵐ ω ∂P, IntegrableOn (G.observe u ω) (Ioc (0:ℝ) T) ∧
        (∫ s in Ioc (0:ℝ) T, G.observe u ω s) = pair μ (G.start T) +
        Real.sqrt 2 * localIntegral W hH hL T ω := by
  obtain ⟨J,op,hJ⟩ := h.operator T
  obtain ⟨hg,he⟩ := op.duality h.paths G
  obtain ⟨i,j,hij⟩ := hJ (G.potential T) hg
  refine ⟨i,j,?_⟩
  filter_upwards [he,hij] with ω hw hj
  rw [← hj]
  exact hw

theorem terminal (h : Solution W γ μ X u) (T : ℝ≥0) (f : ℝ →ᵇ ℝ) (hf : Integrable f) :
    ∃ (hH : PredictableField F (integrand γ u (backward T T f)))
      (hL : LocallySquareIntegrable P (integrand γ u (backward T T f))),
      ∀ᵐ ω ∂P, pair (X T ω) f = pair μ (heat f T) +
        Real.sqrt 2 * localIntegral W hH hL T ω := by
  obtain ⟨J,op,hJ⟩ := h.operator T
  have he := op.terminal h.paths.cadlag h.paths.initial f hf
  obtain ⟨i,j,hij⟩ := hJ (backward T T f) (backward_good T T f)
  refine ⟨i,j,?_⟩
  filter_upwards [he,hij] with ω hw hj
  rw [← hj]
  exact hw

theorem smoothed (h : Solution W γ μ X u) (T : ℝ≥0) {r : ℝ} (hr : (T:ℝ) < r) (y : ℝ) :
    ∃ (hH : PredictableField F (integrand γ u (onTime T (MildKernel.φ r y))))
      (hL : LocallySquareIntegrable P (integrand γ u (onTime T (MildKernel.φ r y)))),
      ∀ᵐ ω ∂P, evolve (X T ω) (r - T) y = evolve μ r y +
        Real.sqrt 2 * localIntegral W hH hL T ω := by
  obtain ⟨J,op,hJ⟩ := h.operator T
  have he := op.smoothed h.paths.cadlag h.paths.initial hr y
  obtain ⟨i,j,hij⟩ := hJ (onTime T (MildKernel.φ r y)) (good_onTime hr y)
  refine ⟨i,j,?_⟩
  filter_upwards [he,hij] with ω hw hj
  rw [← hj]
  exact hw

end Gaussian.Solution

end Unified
