import Unified.MildShiftPRM
import Mathlib.MeasureTheory.Measure.ContinuousPreimage

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal symmDiff
noncomputable section
namespace Unified.Shift
open Unified.Stable
variable {a : Index}

private abbrev ν := (volume : Measure ℝ).comap NNReal.toReal
private instance : SigmaFinite ν := SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable

private def sect (B : Set Point) (z : ℝ × ℝ) := (fun t => (t,z)) ⁻¹' B
private def fiber (B : Set Point) (z : ℝ × ℝ) := NNReal.toReal '' sect B z

private theorem sect_shift (B : Set Point) (z : ℝ × ℝ) (s : ℝ≥0) :
    fiber (pushed s B) z = (fun t : ℝ => t-s) ⁻¹' fiber (B ∩ {p | 0 < p.1}) z := by
  ext x
  constructor
  · rintro ⟨u,⟨⟨v,y⟩,h,e⟩,rfl⟩
    simp only [translate,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨v,h,by simp⟩
  · rintro ⟨v,hv,he⟩
    exact ⟨s+v,⟨(v,z),hv,rfl⟩, by simp [he]⟩

theorem pushed_cont (A : Window a) {d : ℕ → ℝ≥0} {r : ℝ≥0} (ht : Tendsto d atTop (𝓝 r)) :
    Tendsto (fun n => intensity a (pushed (d n) A.carrier ∆ pushed r A.carrier)) atTop (𝓝 0) := by
  let ρ := (volume : Measure ℝ).prod (marks a)
  let B := A.carrier ∩ {p : Point | 0 < p.1}
  have hb : MeasurableSet B := A.measurable.inter (measurableSet_lt measurable_const measurable_fst)
  have hfin : (∫⁻ z, ν (sect B z) ∂ρ) ≠ ∞ := by
    rw [show (∫⁻ z, ν (sect B z) ∂ρ) = intensity a B from (Measure.prod_apply_symm hb).symm]
    exact ne_top_of_le_ne_top A.finite (measure_mono inter_subset_left)
  have hm : Measurable (fun z => ν (sect B z)) := measurable_measure_prodMk_right hb
  let S := fun n => pushed (d n) A.carrier ∆ pushed r A.carrier
  have hs (n) : MeasurableSet (S n) :=
    (pushed_meas _ A.measurable).symmDiff (pushed_meas _ A.measurable)
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  let f : ℝ≥0 → C(ℝ,ℝ) := fun s => ⟨fun t => t-s, by fun_prop⟩
  have hf (s) : MeasurePreserving (f s) volume volume := measurePreserving_sub_right _ _
  have hfr : Tendsto (fun n => f (d n)) atTop (𝓝 (f r)) :=
    ((ContinuousMap.continuous_of_continuous_uncurry f (by unfold f; simp; fun_prop)).tendsto r).comp ht
  have eqn (n z) : ν (sect (S n) z) =
      volume ((f (d n) ⁻¹' fiber B z) ∆ (f r ⁻¹' fiber B z)) := by
    rw [he.comap_apply]
    unfold sect S
    rw [preimage_symmDiff,image_symmDiff he.injective]
    exact congrArg volume (congrArg₂ symmDiff (sect_shift _ _ _) (sect_shift _ _ _))
  unfold sect at eqn
  have hbm (z) : MeasurableSet (fiber B z) :=
    he.measurableSet_image.mpr (measurable_prodMk_right hb)
  change Tendsto (fun n => (ν.prod ρ) (S n)) _ _
  simp_rw [Measure.prod_apply_symm (hs _)]
  rw [← lintegral_zero (μ:=ρ)]
  refine tendsto_lintegral_of_dominated_convergence (fun z => ν (sect B z) + ν (sect B z))
    (fun n => measurable_measure_prodMk_right (hs n)) ?_ ?_ ?_
  · intro n
    filter_upwards with z
    rw [eqn,he.comap_apply]
    refine (measure_mono (symmDiff_subset_union ..)).trans ((measure_union_le ..).trans ?_)
    rw [(hf _).measure_preimage (hbm z).nullMeasurableSet,
      (hf _).measure_preimage (hbm z).nullMeasurableSet]
    exact le_rfl
  · rw [lintegral_add_left hm]
    exact ENNReal.add_ne_top.mpr ⟨hfin,hfin⟩
  · filter_upwards [ae_lt_top hm hfin] with z hz
    simp_rw [eqn]
    rw [he.comap_apply] at hz
    exact tendsto_measure_symmDiff_preimage_nhds_zero hfr (.of_forall fun n => hf _) (hf _)
      (hbm z).nullMeasurableSet hz.ne
end Unified.Shift
