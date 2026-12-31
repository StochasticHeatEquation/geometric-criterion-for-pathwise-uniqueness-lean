import Unified.Theory10.StateOrder
import Unified.Theory10.Source
import Mathlib.MeasureTheory.Measure.Sub

open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10
open Classical

/-- Test domination on a countable family before subtracting measures.
This makes the operation measurable even on the exceptional samples. -/
theorem measurable_domination
    {Ω : Type*} [m : MeasurableSpace Ω] {X Y : Ω → FiniteMeasure ℝ}
    (hx : Measurable X) (hy : Measurable Y) :
    MeasurableSet {ω | (X ω).toMeasure ≤ (Y ω).toMeasure} := by
  have e : {ω | (X ω).toMeasure ≤ (Y ω).toMeasure} =
      ⋂ d : BasisFamily, {ω | (X ω).toMeasure (openUnion d) ≤ (Y ω).toMeasure (openUnion d)} := by
    ext ω
    simp only [mem_ofPred_eq,mem_iInter]
    exact ⟨fun h d => h (openUnion d),measure_order⟩
  rw [e]
  apply MeasurableSet.iInter
  intro d
  have hm := Measure.measurable_coe (openUnion_open d).measurableSet
  exact measurableSet_le (hm.comp (measurable_subtypeVal.comp hx))
    (hm.comp (measurable_subtypeVal.comp hy))

def finiteResidual
    (μ ν : FiniteMeasure ℝ) : FiniteMeasure ℝ :=
  ⟨ν.toMeasure - μ.toMeasure, inferInstance⟩

def measure_excess
    (μ ν : FiniteMeasure ℝ) : FiniteMeasure ℝ :=
  if μ.toMeasure ≤ ν.toMeasure then finiteResidual μ ν else 0

theorem measurable_excess
    {Ω : Type*} [m : MeasurableSpace Ω] {X Y : Ω → FiniteMeasure ℝ}
    (hx : Measurable X) (hy : Measurable Y) :
    Measurable (fun ω => measure_excess (X ω) (Y ω)) := by
  have hd := measurable_domination hx hy
  have hm : Measurable (fun ω => (measure_excess (X ω) (Y ω)).toMeasure) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have e : (fun ω => (measure_excess (X ω) (Y ω)).toMeasure s) =
        {ω | (X ω).toMeasure ≤ (Y ω).toMeasure}.indicator
          (fun ω => (Y ω).toMeasure s - (X ω).toMeasure s) := by
      funext ω
      by_cases h : (X ω).toMeasure ≤ (Y ω).toMeasure
      · rw [measure_excess,ite_eq_left h,indicator_of_mem (show ω ∈ {ω | (X ω).toMeasure ≤ (Y ω).toMeasure} from h)]
        exact Measure.sub_apply hs h
      rw [measure_excess,ite_eq_right h,indicator_of_notMem (show ω ∉ {ω | (X ω).toMeasure ≤ (Y ω).toMeasure} from h)]
      rfl
    rw [e]
    have hm' := Measure.measurable_coe hs
    exact ((hm'.comp (measurable_subtypeVal.comp hy)).sub
      (hm'.comp (measurable_subtypeVal.comp hx))).indicator hd
  exact hm.subtype_mk

theorem excess_decomposition
    {μ ν : FiniteMeasure ℝ} (h : μ.toMeasure ≤ ν.toMeasure) :
    ν.toMeasure = μ.toMeasure + (measure_excess μ ν).toMeasure := by
  rw [measure_excess,ite_eq_left h,add_comm]
  exact (Measure.sub_add_cancel_of_le h).symm

theorem excess_start_flow
    {μ ν : FiniteMeasure ℝ} (h : μ.toMeasure ≤ ν.toMeasure) (t x : ℝ) :
    HeatStart.evolve ν t x = HeatStart.evolve μ t x +
      HeatStart.evolve (measure_excess μ ν) t x := by
  by_cases ht : 0 < t
  · unfold HeatStart.evolve
    rw [excess_decomposition h]
    exact integral_add_measure (HeatStart.slice_integrable μ ht x)
      (HeatStart.slice_integrable (measure_excess μ ν) ht x)
  simp [HeatStart.evolve,heatKernel,ht]

theorem excess_mass_read
    {μ ν : FiniteMeasure ℝ} (h : μ.toMeasure ≤ ν.toMeasure)
    {f : ℝ≥0 × ℝ → ℝ} {B : ℝ} (hf : Measurable f) (hB : ∀ p, ‖f p‖ ≤ B)
    (s : ℝ≥0) :
    massRead f s ν = massRead f s μ + massRead f s (measure_excess μ ν) := by
  unfold massRead
  rw [excess_decomposition h]
  exact integral_add_measure (massRead_mem hf hB s μ)
    (massRead_mem hf hB s (measure_excess μ ν))

/-- The residual measure is known at time zero even if domination holds
only almost surely. Both the mild input and every test split on that event. -/
theorem initial_excess
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {ξ ν : Ω → FiniteMeasure ℝ} (hξ : Measurable[F 0] ξ) (hν : Measurable[F 0] ν)
    (ho : ∀ᵐ ω ∂P, (ξ ω).toMeasure ≤ (ν ω).toMeasure) :
    let ρ := fun ω => measure_excess (ξ ω) (ν ω)
    Measurable[F 0] ρ ∧ ∀ᵐ ω ∂P,
      (ν ω).toMeasure = (ξ ω).toMeasure + (ρ ω).toMeasure ∧
      (∀ p, startFlow ν ω p = startFlow ξ ω p + startFlow ρ ω p) ∧
      ∀ (f : ℝ≥0 × ℝ → ℝ) (B : ℝ), Measurable f → (∀ p, ‖f p‖ ≤ B) →
        startRead ν f ω = startRead ξ f ω + startRead ρ f ω := by
  refine ⟨@measurable_excess Ω (F 0) ξ ν hξ hν,?_⟩
  filter_upwards [ho] with ω h
  exact ⟨excess_decomposition h,fun p => excess_start_flow h p.1 p.2,
    fun _ _ hf hB => excess_mass_read h hf hB 0⟩

end SHEUnified.R2
