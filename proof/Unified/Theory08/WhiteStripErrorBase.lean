import Unified.Theory01.WhiteSuccessHeat
import Unified.Local16.ExpHeight
import Unified.Theory05.ShiftControl
import Unified.RegularWhiteStop
import Unified.MildGaussianBase

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Theory05.Walsh
open Unified.Gaussian Unified.Mild Unified.Local16 Unified.Theory01.WhiteSuccess
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Theory08.WhiteStrip

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {T : ℝ≥0} {φ : Mild.Family}
    {D B γ L M K N q R : ℝ} {A : ℝ →ᵇ ℝ} {S : Set ℝ}

structure Envelope (D B : ℝ) (T : ℝ≥0) (φ : Mild.Family) : Prop where
  meas : Measurable (Function.uncurry φ)
  lap : Measurable (Function.uncurry (Mild.spaceDeriv φ))
  bound : ∀ s ∈ Icc (0:ℝ) (T:ℝ), ∀ y,
    |φ s y| + |Mild.spaceDeriv φ s y| ≤ B * heatKernel (D/3) y

def weighted (D : ℝ) (u : Paths.Field Ω) (ω : Ω) (p : ℝ × ℝ) :=
  ENNReal.ofReal (Weighted.w D p * (u p.1.toNNReal ω p.2 : ℝ))

def Moment (Q : Measure Ω) (u : Paths.Field Ω) (D q L : ℝ) (T : ℝ≥0) : Prop :=
  (∫⁻ ω, Weighted.l2 T (weighted D u ω) ^ q ∂Q) ≤ ENNReal.ofReal L

def laplace (X : Paths.Process Ω) (T : ℝ≥0) (φ : Mild.Family) (ω : Ω) :=
  1/2 * ∫ s in Ioc (0:ℝ) T, pair (X s.toNNReal ω) (Mild.spaceDeriv φ s)

def high (A : ℝ → ℝ) (φ : Mild.Family) (u : Paths.Field Ω) (N : ℝ) (ω : Ω) (z : ℝ × ℝ) :=
  if N < (u z.1.toNNReal ω z.2 : ℝ) then
    A z.2 * φ z.1 z.2 * (u z.1.toNNReal ω z.2 : ℝ) else 0

def missed (A : ℝ → ℝ) (T : ℝ≥0) (φ : Mild.Family) (u : Paths.Field Ω) (N : ℝ) (ω : Ω) :=
  (T:ℝ)⁻¹ * ∫ s in Ioc (0:ℝ) T, ∫ y, high A φ u N ω (s,y)

theorem density_meas (hu : Paths.PredictableField F.predictable u) :
    Measurable (fun z : Ω × ℝ × ℝ => (u z.2.1.toNNReal z.1 z.2.2 : ℝ)) := by
  have h : F.predictable ≤ (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) :=
    measurableSpace_le_predictable_of_measurableSet
      (fun A hA => (measurableSet_singleton _).prod (F.le _ A hA))
      (fun i A hA => measurableSet_Ioi.prod (F.le i A hA))
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) :=
    Measurable.mono hu (MeasurableSpace.prod_mono h le_rfl) le_rfl
  exact NNReal.continuous_coe.measurable.comp (hm.comp
    (((measurable_real_toNNReal.comp (measurable_fst.comp measurable_snd)).prodMk
      measurable_fst).prodMk (measurable_snd.comp measurable_snd)))

theorem weighted_meas (hu : Paths.PredictableField F.predictable u) (D : ℝ) (ω : Ω) :
    Measurable (weighted D u ω) :=
  ((Weighted.measurable_w D).mul ((density_meas hu).comp
    ((measurable_const (a := ω)).prodMk measurable_id))).ennreal_ofReal

theorem Envelope.good (e : Envelope D B T φ) (hd : 16 ≤ D) (hb : 0 ≤ B) :
    Mild.Good (Mild.onTime T φ) := by
  have hp : 0 < D/3 := by linarith
  refine ⟨?_, B * heatKernel (D/3) 0, fun z => ?_⟩
  · have he : Mild.onTime T φ = (Prod.fst ⁻¹' Ioc 0 T).indicator
        (fun z : ℝ≥0 × ℝ => φ z.1 z.2) := by
      ext z
      by_cases h : z.1 ∈ Ioc 0 T <;> simp [Mild.onTime,h]
    rw [he]
    exact (e.meas.comp ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk
      measurable_snd)).indicator (measurable_fst measurableSet_Ioc)
  · unfold Mild.onTime
    by_cases ht : z.1 ∈ Ioc 0 T
    · rw [indicator_of_mem ht, Real.norm_eq_abs]
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans
        ((e.bound _ ⟨z.1.coe_nonneg,ht.2⟩ z.2).trans
          (mul_le_mul_of_nonneg_left (heatKernel_le_at_zero hp z.2) hb))
    rw [indicator_of_notMem ht,norm_zero]
    exact mul_nonneg hb (heatKernel_nonneg _ _)

end Unified.Theory08.WhiteStrip
