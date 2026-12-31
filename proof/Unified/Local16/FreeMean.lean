import Unified.Local16.FreeHeat
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

open MeasureTheory Set Filter Topology Unified.Gaussian SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {T : ℝ≥0} {k γ q C b t R M : ℝ}
  {f g : ℝ → ℝ}

/-- The common fixed-time fields of Actual.TerminalResult at a single exponent q. -/
structure FreeDensity (P : Measure Ω) (X : Paths.Process Ω) (μ : FiniteMeasure ℝ)
    (T : ℝ≥0) (k γ q C : ℝ) (U : ℝ → Ω → ℝ≥0) : Prop where
  measurable : Measurable (Function.uncurry U)
  density : ∀ᵐ w ∂P, (X T w : Measure ℝ) = Paths.densityMeasure (fun x => U x w)
  integrable : ∀ x, Integrable (fun w => (U x w : ℝ)) P
  mean : ∀ x, (∫ w, (U x w : ℝ) ∂P) = HeatStart.evolve μ T x
  moment : ∀ x, eLpNorm (fun w => (U x w : ℝ) - HeatStart.evolve μ T x) (ENNReal.ofReal q) P ≤
    ENNReal.ofReal (C * ((T:ℝ)^k + (T:ℝ)^(k*(1-γ))*HeatStart.evolve μ T x^γ))

variable {U : ℝ → Ω → ℝ≥0}

def freeMean (μ : FiniteMeasure ℝ) (t : ℝ) (f : ℝ → ℝ) := ∫ x, f x * HeatStart.evolve μ t x

theorem free_product (μ : FiniteMeasure ℝ) (ht : 0 < t) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ b) : Integrable (fun x => f x * HeatStart.evolve μ t x) :=
  (HeatStart.integrable μ ht).bdd_mul hf.aestronglyMeasurable (ae_of_all _ hb)

omit [IsProbabilityMeasure P] in
theorem FreeDensity.pair_eq (h : FreeDensity P X μ T k γ q C U) (f : ℝ → ℝ) :
    (fun w => pair (X T w) f) =ᵐ[P] fun w => ∫ x, f x * (U x w : ℝ) := by
  filter_upwards [h.density] with w hw
  have hm : Measurable (fun x => U x w) := h.measurable.comp (measurable_prodMk_right (y := w))
  rw [pair,hw,Paths.densityMeasure,integral_withDensity_eq_integral_smul hm]
  simp only [NNReal.smul_def,smul_eq_mul,mul_comm]

theorem FreeDensity.pair_mean (h : FreeDensity P X μ T k γ q C U)
    (ht : 0 < (T:ℝ)) (hf : Measurable f) (hn : 0 ≤ f) (hb : ∀ x, ‖f x‖ ≤ b) :
    Integrable (fun w => pair (X T w) f) P ∧
    (∫ w, pair (X T w) f ∂P) = freeMean μ T f ∧
    ∀ᵐ w ∂P, Integrable (fun x => f x * (U x w : ℝ)) := by
  have hi : Integrable (fun z : ℝ × Ω => f z.1 * (U z.1 z.2 : ℝ)) (volume.prod P) := by
    have hm := (hf.comp measurable_fst).mul (NNReal.continuous_coe.measurable.comp h.measurable)
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x => (h.integrable x).const_mul (f x),?_⟩
    change Integrable (fun x => ∫ w, ‖f x * (U x w : ℝ)‖ ∂P)
    simp_rw [Real.norm_of_nonneg (mul_nonneg (hn _) (NNReal.coe_nonneg _)),integral_const_mul,h.mean]
    exact free_product μ ht hf hb
  refine ⟨hi.integral_prod_right.congr (h.pair_eq f).symm,?_,hi.prod_left_ae⟩
  rw [integral_congr_ae (h.pair_eq f),
    (integral_integral_swap (f := fun x w => f x * (U x w : ℝ)) hi).symm]
  simp_rw [integral_const_mul,h.mean]
  rfl

theorem FreeDensity.mass32 (h : FreeDensity P X μ T k γ q C U)
    (ht : (T:ℝ) ∈ Icc (1/2:ℝ) 1) (hm : pair μ (heatKernel 64) ≤ b * M) :
    Integrable (fun w => pair (X T w) (heatKernel 32)) P ∧
    (∫ w, pair (X T w) (heatKernel 32) ∂P) ≤ freeHigh 0 * b * M := by
  have hp : (0:ℝ) < 32 := by norm_num
  obtain ⟨hi,he,_⟩ := h.pair_mean (by linarith [ht.1]) (continuous_heatKernel hp).measurable
    (heatKernel_nonneg 32) (b := heatKernel 32 0) (fun x => by
      rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
      exact heatKernel_le_at_zero hp x)
  exact ⟨hi,he.trans_le ((free_mass_heat ht μ).trans
    ((mul_le_mul_of_nonneg_left hm (freeHigh_pos _).le).trans_eq (mul_assoc ..).symm))⟩

end Unified.Local16.Control
