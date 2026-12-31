import Unified.BridgeSolution
import SheTheorem.HeatKernel

/-! Deterministic time-dependent tests of the compensated noise.
This constructs stochastic integrals. The weak identity for evolving tests
requires separate work. -/
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} {u : Paths.Field Ω} {γ : ℝ}
    {f : ℝ≥0 × ℝ → ℝ} {B : ℝ}

def timeMarkField (γ : ℝ) (u : Paths.Field Ω) (f : ℝ≥0 × ℝ → ℝ) (p : Ω × Point) :=
  f (p.2.1,p.2.2.1) * (u p.2.1 p.1 p.2.2.1 : ℝ)^γ * max p.2.2.2 0

theorem timeMarkField_predictable (hu : Paths.PredictableField F.predictable u)
    (γ : ℝ) (hf : Measurable f) : MarkedPredictable F (timeMarkField γ u f) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := hu
  have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => p.1.1) :=
    (SheTheorem.Picard.predictable_time (F := F)).comp measurable_fst
  have hx : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => p.2.1) :=
    measurable_fst.comp measurable_snd
  have hv := hm.comp (measurable_fst.prodMk hx)
  have htest := hf.comp (ht.prodMk hx)
  exact (htest.mul ((NNReal.continuous_coe.measurable.comp hv).pow_const γ)).mul
    ((measurable_snd.comp measurable_snd).max measurable_const)

open Unified.Clock in
theorem timeMarkField_localCost (hu : Paths.PredictableField F.predictable u)
    (hγ : 0 ≤ γ) (hb : ∀ z, ‖f z‖ ≤ B)
    (hc : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, power u (a.val*γ) ω p ∂spaceTime T) < ∞) :
    LocalCost a P (timeMarkField γ u f) := by
  have h := localCost_of_clock hu hγ (f := fun _ => B) measurable_const
    (fun _ => le_rfl) hc
  intro T
  filter_upwards [h T] with ω hw
  refine lt_of_le_of_lt (lintegral_mono ?_) hw
  intro p
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb (p.1,p.2.1))
  have he : ‖timeMarkField γ u f (ω,p)‖ₑ ≤ ‖markField γ u (fun _ => B) ω p‖ₑ := by
    simp only [timeMarkField,markField,← ofReal_norm,norm_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((hb _).trans_eq (Real.norm_of_nonneg hB).symm)
        (norm_nonneg _)) (norm_nonneg _))
  exact min_le_min (pow_le_pow_left₀ zero_le he 2) he

variable [IsProbabilityMeasure P] {D : MarkedPRM a P F} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} [F.IsComplete P] [F.IsRightContinuous]

theorem LocalSolution.time_test_version (h : LocalSolution D γ μ X u)
    (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ B) :
    ∃ I, Compensated D (timeMarkField γ u f) I ∧ Adapted F I ∧
      Measurable (Function.uncurry I) ∧ ∀ ω, IsCadlag (fun t => I t ω) := by
  apply (D.exists_compensated_iff (timeMarkField_predictable h.paths.predictable γ hf)).mpr
  exact timeMarkField_localCost h.paths.predictable
    ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).le.trans h.admissible.1)
    hb h.global_clock

/-- Backward heat evolution with the half-Laplacian kernel, set to zero
at and after the terminal time. -/
def backwardTest (t : ℝ≥0) (φ : ℝ → ℝ) (z : ℝ≥0 × ℝ) :=
  ∫ y, heatKernel ((t : ℝ) - z.1) (z.2 - y) * φ y

variable {φ : ℝ → ℝ}

theorem backwardTest_zero {t : ℝ≥0} {z : ℝ≥0 × ℝ} (hz : t ≤ z.1) :
    backwardTest t φ z = 0 := by
  have h : ¬ 0 < (t : ℝ) - z.1 := not_lt.mpr (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hz))
  simp [backwardTest,heatKernel,h]

theorem backwardTest_measurable (t : ℝ≥0) (hφ : Measurable φ) :
    Measurable (backwardTest t φ) := by
  have hm : Measurable (fun p : (ℝ≥0 × ℝ) × ℝ =>
      heatKernel ((t : ℝ) - p.1.1) (p.1.2 - p.2) * φ p.2) := by
    apply Measurable.mul _ (hφ.comp measurable_snd)
    unfold heatKernel
    apply Measurable.ite (measurableSet_lt measurable_const
      (measurable_const.sub (NNReal.continuous_coe.measurable.comp measurable_fst.fst)))
      _ measurable_const
    fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem backwardTest_bound (t : ℝ≥0) (hφ : Measurable φ) (hb : ∀ y, ‖φ y‖ ≤ B)
    (z : ℝ≥0 × ℝ) : ‖backwardTest t φ z‖ ≤ B := by
  rcases lt_or_ge z.1 t with h|h
  · have hp := sub_pos.mpr (NNReal.coe_lt_coe.mpr h)
    have hi := integrable_heatKernel_sub hp z.2
    have hm := hi.mul_bdd hφ.aestronglyMeasurable (ae_of_all _ hb)
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono hm.norm (hi.mul_const B) ?_).trans_eq ?_)
    · intro y
      dsimp only
      rw [norm_mul, Real.norm_of_nonneg (heatKernel_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (hb y) (heatKernel_nonneg _ _)
    · rw [integral_mul_const, integral_heatKernel_sub hp, one_mul]
  rw [backwardTest_zero h, norm_zero]
  exact (norm_nonneg _).trans (hb 0)

theorem LocalSolution.backward_test_version (h : LocalSolution D γ μ X u)
    (t : ℝ≥0) (hφ : Continuous φ) (hb : ∀ y, ‖φ y‖ ≤ B) :
    ∃ I, Compensated D (timeMarkField γ u (backwardTest t φ)) I ∧ Adapted F I ∧
      Measurable (Function.uncurry I) ∧ ∀ ω, IsCadlag (fun r => I r ω) :=
  h.time_test_version (backwardTest_measurable t hφ.measurable)
    (backwardTest_bound t hφ.measurable hb)

end Unified.Stable
#print axioms Unified.Stable.timeMarkField_predictable
#print axioms Unified.Stable.timeMarkField_localCost
#print axioms Unified.Stable.LocalSolution.time_test_version
#print axioms Unified.Stable.backwardTest_zero
#print axioms Unified.Stable.backwardTest_measurable
#print axioms Unified.Stable.backwardTest_bound
#print axioms Unified.Stable.LocalSolution.backward_test_version
