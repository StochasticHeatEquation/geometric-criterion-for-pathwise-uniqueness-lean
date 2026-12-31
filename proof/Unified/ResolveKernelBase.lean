import Unified.ResolveIdentify
import Unified.RenewDensityBorel
import Unified.ResolveProbe
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.CondDistrib
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Resolve
namespace Decode
abbrev Box := Cube ProbeIndex


open Paths Shift

lemma code_inj : Function.Injective code := by
  intro x y h
  have he : Measure.dirac x = Measure.dirac y := code_law_injective (by
    rw [Measure.map_dirac' measurable_code, Measure.map_dirac' measurable_code,h])
  apply Subtype.ext
  apply Measure.ext
  intro S hS
  have hm : Measurable (fun μ : State => (μ : Measure ℝ) S) :=
    (Measure.measurable_coe hS).comp measurable_subtypeVal
  have hh := congrArg (Measure.map (fun μ : State => (μ : Measure ℝ) S)) he
  rw [Measure.map_dirac' hm, Measure.map_dirac' hm] at hh
  exact dirac_eq_dirac_iff.mp hh

private def domain : Set C(ℝ,ℝ≥0) := {v | densityMeasure v univ < ∞}

private theorem density_meas (s : Set ℝ) (hs : MeasurableSet s) :
    Measurable (fun v : C(ℝ,ℝ≥0) => densityMeasure v s) := by
  simp only [densityMeasure,withDensity_apply _ hs]
  apply Measurable.lintegral_prod_right
  exact (show Continuous (fun z : C(ℝ,ℝ≥0) × ℝ => z.1 z.2) by fun_prop).measurable.coe_nnreal_ennreal

private def profile (v : domain) : State := ⟨densityMeasure v.val,⟨v.property⟩⟩

private lemma meas_profile : Measurable profile := by
  have hm : Measurable (fun v : domain => densityMeasure v.val) :=
    Measure.measurable_of_measurable_coe _ fun s hs => (density_meas s hs).comp measurable_subtypeVal
  exact hm.subtype_mk

private lemma embedding : MeasurableEmbedding (code ∘ profile) := by
  have hd : MeasurableSet domain := measurableSet_lt (density_meas _ MeasurableSet.univ) measurable_const
  have : StandardBorelSpace domain := hd.standardBorel
  apply (measurable_code.comp meas_profile).measurableEmbedding
  intro v w he
  exact Subtype.ext (ContinuousMap.coe_injective
    (density_unique v.val.continuous w.val.continuous (congrArg Subtype.val (code_inj he))))

def unpack := Function.extend (code ∘ profile) profile (fun _ => 0)

lemma meas_unpack : Measurable unpack :=
  embedding.measurable_extend meas_profile measurable_const

lemma unpack_code {μ : State} (h : μ ∈ regularMeasures) : unpack (code μ) = μ := by
  have he := recover_spec h
  let v : domain := ⟨recoveredProfile μ, by
    change densityMeasure (recoveredProfile μ) univ < ∞
    rw [← he]
    exact measure_lt_top _ _⟩
  have hv : μ = profile v := Subtype.ext he
  rw [hv]
  exact embedding.injective.extend_apply profile (fun _ => 0) v

end Decode
end Unified.Resolve
#print axioms Unified.Resolve.Decode.unpack_code
