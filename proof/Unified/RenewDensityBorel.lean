import Unified.RenewPaths
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence

open MeasureTheory Set Filter Topology TopologicalSpace MeasurableSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Paths

private def record (μ : Measure ℝ) (q : ℚ) := μ (Iic (q:ℝ))

private theorem record_meas : Measurable record :=
  Measurable.of_eval fun _ => Measure.measurable_coe measurableSet_Iic

private theorem record_inj {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (he : record μ = record ν) : μ = ν := by
  apply Measure.ext_of_Iic
  intro a
  obtain ⟨q,hq,hgt,ht⟩ := Real.exists_seq_rat_strictAnti_tendsto a
  let S := fun n => Iic (q n : ℝ)
  have ha : Antitone S := fun _ _ h => Iic_subset_Iic.mpr (by exact_mod_cast hq.antitone h)
  have hS : (⋂ n, S n) = Iic a := by
    ext x
    rw [mem_iInter,mem_Iic]
    exact ⟨fun h => ge_of_tendsto ht (Eventually.of_forall h),
      fun h n => h.trans (hgt n).le⟩
  have lim (ρ : Measure ℝ) [IsFiniteMeasure ρ] : Tendsto (ρ ∘ S) atTop (𝓝 (ρ (Iic a))) := by
    rw [← hS]
    exact tendsto_measure_iInter_atTop (fun _ => measurableSet_Iic.nullMeasurableSet)
      ha ⟨0,measure_ne_top _ _⟩
  exact tendsto_nhds_unique (lim μ) ((lim ν).congr'
    (Eventually.of_forall fun n => (congrFun he (q n)).symm))

private theorem density_eval (s : Set ℝ) (hs : MeasurableSet s) :
    Measurable (fun v : C(ℝ,ℝ≥0) => densityMeasure v s) := by
  simp only [densityMeasure,withDensity_apply _ hs]
  apply Measurable.lintegral_prod_right
  exact (show Continuous (fun z : C(ℝ,ℝ≥0) × ℝ => z.1 z.2) by fun_prop).measurable.coe_nnreal_ennreal

private def profiles : Set C(ℝ,ℝ≥0) := {v | densityMeasure v univ < ∞}
private theorem profiles_meas : MeasurableSet profiles :=
  measurableSet_lt (density_eval _ MeasurableSet.univ) measurable_const

private def encode (v : profiles) := record (densityMeasure v.val)

private theorem encoded_finite (v : profiles) : IsFiniteMeasure (densityMeasure v.val) :=
  ⟨v.property⟩

private theorem encoding : MeasurableEmbedding encode := by
  have : StandardBorelSpace profiles := profiles_meas.standardBorel
  have hm : Measurable encode := Measurable.of_eval fun q =>
    (density_eval (Iic (q:ℝ)) measurableSet_Iic).comp measurable_subtypeVal
  apply hm.measurableEmbedding
  intro v w he
  have := encoded_finite v
  have := encoded_finite w
  exact Subtype.ext (ContinuousMap.coe_injective
    (density_unique v.val.continuous w.val.continuous (record_inj he)))


/-- The finite measures admitting a continuous nonnegative density. -/
def regularMeasures : Set (FiniteMeasure ℝ) :=
  {μ | ∃ v : ℝ → ℝ≥0, Continuous v ∧ (μ : Measure ℝ) = densityMeasure v}

private theorem has_code (μ : FiniteMeasure ℝ) :
    μ ∈ regularMeasures ↔ record (μ : Measure ℝ) ∈ range encode := by
  constructor
  · rintro ⟨v,hv,he⟩
    refine ⟨⟨⟨v,hv⟩,?_⟩,?_⟩
    · change densityMeasure v univ < ∞
      rw [← he]
      exact measure_lt_top _ _
    · exact congrArg record he.symm
  · rintro ⟨v,hv⟩
    have := encoded_finite v
    exact ⟨v.val,v.val.continuous,record_inj hv.symm⟩

theorem measurable_regularMeasures : MeasurableSet regularMeasures := by
  have he : regularMeasures =
      (fun μ : FiniteMeasure ℝ => record (μ : Measure ℝ)) ⁻¹' range encode :=
    Set.ext has_code
  rw [he]
  exact (record_meas.comp measurable_subtypeVal) encoding.measurableSet_range

/-- Canonical recovery of the continuous density, with zero outside its domain. -/
def recoveredProfile (μ : FiniteMeasure ℝ) : C(ℝ,ℝ≥0) :=
  Function.extend encode (fun v => v.val) (fun _ => 0) (record (μ : Measure ℝ))

theorem measurable_recover : Measurable recoveredProfile :=
  (encoding.measurable_extend measurable_subtypeVal measurable_const).comp
    (record_meas.comp measurable_subtypeVal)

theorem recover_spec {μ : FiniteMeasure ℝ} (h : μ ∈ regularMeasures) :
    (μ : Measure ℝ) = densityMeasure (recoveredProfile μ) := by
  obtain ⟨v,hv⟩ := (has_code μ).mp h
  have := encoded_finite v
  unfold recoveredProfile
  rw [← hv,encoding.injective.extend_apply]
  exact record_inj hv.symm

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → FiniteMeasure ℝ}

/-- Membership in the Borel set of regular measures supplies a version measurable
at every spatial argument, with a single exceptional set for measure equality. -/
theorem recover_ae (hm : Measurable Y) (hy : ∀ᵐ ω ∂P, Y ω ∈ regularMeasures) :
    ∃ v : Ω → ℝ → ℝ≥0, (∀ x, Measurable fun ω => v ω x) ∧
      ∀ᵐ ω ∂P, Continuous (v ω) ∧ (Y ω : Measure ℝ) = densityMeasure (v ω) :=
  ⟨fun ω => recoveredProfile (Y ω),fun x => (ContinuousMap.measurable_eval x).comp
    (measurable_recover.comp hm),hy.mono fun ω hω => ⟨(recoveredProfile (Y ω)).continuous,recover_spec hω⟩⟩

end Unified.Shift
