import Unified.RebaseRestart
import Unified.HolderSolution

/-! Conditional laws of finite measures through the standard Borel space
of continuous profiles. The conditioning σ-algebra may be the entire
stopped past. No uniqueness in law is used. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Paths

def assemble (v : C(ℝ,ℝ≥0)) : FiniteMeasure ℝ :=
  if h : densityMeasure v univ < ∞ then ⟨densityMeasure v,⟨h⟩⟩ else 0

theorem measurable_assemble : Measurable assemble := by
  have hd : Measurable (fun v : C(ℝ,ℝ≥0) => densityMeasure v) := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    simp only [densityMeasure,withDensity_apply _ hS]
    apply Measurable.lintegral_prod_right
    exact (show Continuous (fun z : C(ℝ,ℝ≥0) × ℝ => z.1 z.2) by fun_prop).measurable.coe_nnreal_ennreal
  have hm : MeasurableSet {v : C(ℝ,ℝ≥0) | densityMeasure v univ < ∞} :=
    measurableSet_lt ((Measure.measurable_coe MeasurableSet.univ).comp hd) measurable_const
  have he (v : C(ℝ,ℝ≥0)) : (assemble v : Measure ℝ) =
      if densityMeasure v univ < ∞ then densityMeasure v else 0 := by
    unfold assemble
    by_cases h : densityMeasure v univ < ∞
    · erw [dite_eq_left h,ite_eq_left h]
      rfl
    erw [dite_eq_right h,ite_eq_right h]
    rfl
  have hh : Measurable (fun v => (assemble v : Measure ℝ)) := by
    simp_rw [he]
    exact Measurable.ite hm hd measurable_const
  exact hh.subtype_mk

theorem assemble_recover {μ : FiniteMeasure ℝ} (h : μ ∈ regularMeasures) :
    assemble (recoveredProfile μ) = μ := by
  have ht : densityMeasure (recoveredProfile μ) univ < ∞ := by
    rw [← recover_spec h]
    exact measure_lt_top _ _
  unfold assemble
  erw [dite_eq_left ht]
  exact Subtype.ext (recover_spec h).symm

theorem assemble_regular (v : C(ℝ,ℝ≥0)) : assemble v ∈ regularMeasures := by
  unfold assemble
  by_cases h : densityMeasure v univ < ∞
  · erw [dite_eq_left h]
    exact ⟨v,v.continuous,rfl⟩
  · erw [dite_eq_right h]
    refine ⟨fun _ => 0,continuous_const,?_⟩
    simp [densityMeasure]

variable {Ω : Type*} {g : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → FiniteMeasure ℝ}

def stateLaw (g : MeasurableSpace Ω) (P : @Measure Ω m) [IsProbabilityMeasure P]
    (Y : Ω → FiniteMeasure ℝ) : @Kernel Ω (FiniteMeasure ℝ) g _ :=
  (@condDistrib Ω Ω C(ℝ,ℝ≥0) _ _ _ m g (recoveredProfile ∘ Y) id P _).map assemble

instance stateLaw_probability : IsMarkovKernel (stateLaw g P Y) :=
  Kernel.IsMarkovKernel.map _ measurable_assemble

theorem stateLaw_regular (ω : Ω) :
    stateLaw g P Y ω regularMeasures = 1 := by
  rw [stateLaw,Kernel.map_apply' _ measurable_assemble _ measurable_regularMeasures,
    show assemble ⁻¹' regularMeasures = univ from eq_univ_of_forall assemble_regular,measure_univ]

theorem stateLaw_restrict (hg : g ≤ m) (hy : Measurable Y)
    (hr : ∀ᵐ ω ∂P, Y ω ∈ regularMeasures) {B : Set Ω} (hb : MeasurableSet[g] B) :
    (P.restrict B).map Y = (P.restrict B).bind (stateLaw g P Y) := by
  have hx : Measurable[m,g] (id : Ω → Ω) := fun _ hs => hg _ hs
  have hm := (stateLaw g P Y).measurable.mono hg le_rfl
  ext A ha
  rw [Measure.map_apply hy ha,Measure.restrict_apply (hy ha),inter_comm,
    Measure.bind_apply ha hm.aemeasurable]
  simp_rw [stateLaw,Kernel.map_apply' _ measurable_assemble _ ha]
  refine Eq.trans ?_ (setLIntegral_preimage_condDistrib (μ:=P) hx
    (measurable_recover.comp hy).aemeasurable (measurable_assemble ha) hb).symm
  apply measure_congr
  filter_upwards [hr] with ω hw
  simp only [mem_inter_iff,mem_preimage,id_eq,Function.comp_apply,assemble_recover hw]

end Unified.Shift
