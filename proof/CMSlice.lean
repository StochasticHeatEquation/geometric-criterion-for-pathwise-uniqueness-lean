import CMLink

/-! Disintegration of the *completed* canonical law in the independent
initial state. Descending is valid for arbitrary predicates. For the reverse
implication we supply a measurable event and pass through a Borel version. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight Unified
namespace DotCM.Mix
open Canon
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {E : Type*} [n : MeasurableSpace E]
    (W : WhiteNoise P F) (ν : Measure E) [IsProbabilityMeasure ν]

def slice (a : E) (ω : Ω) : Sample W ν := (totalWhite W ω,a)

theorem swap_mp :
    MeasurePreserving (fun z : E × Ω => (totalWhite W z.2,z.1))
      (ν.prod P) (base W ν) :=
  (encode_mp W ν).comp Measure.measurePreserving_swap

theorem project_mp : MeasurePreserving (input W ν) (law W ν) (base W ν) := by
  refine ⟨input_meas W ν,?_⟩
  ext A hA
  rw [Measure.map_apply (input_meas W ν) hA]
  rfl

theorem down {p : Sample W ν → Prop} (hp : ∀ᵐ z ∂law W ν, p z) :
    ∀ᵐ a ∂ν, ∀ᵐ ω ∂P, p (slice W ν a ω) := by
  have h : ∀ᵐ z ∂base W ν, p z := hp
  exact Measure.ae_ae_of_ae_prod ((swap_mp W ν).quasiMeasurePreserving.ae h)

theorem up {p : Sample W ν → Prop} (hm : MeasurableSet {z | p z})
    (hp : ∀ᵐ a ∂ν, ∀ᵐ ω ∂P, p (slice W ν a ω)) :
    ∀ᵐ z ∂law W ν, p z := by
  obtain ⟨A,hA,he⟩ := (show NullMeasurableSet (rawSet W ν {z | p z}) (base W ν) from hm)
  have he' : {z | p z} =ᵐ[law W ν] input W ν ⁻¹' A := he
  have h : ∀ᵐ z ∂base W ν, z ∈ A := by
    have mp := swap_mp W ν
    rw [← mp.map_eq]
    apply (ae_map_iff mp.measurable.aemeasurable hA).mpr
    apply (Measure.ae_prod_iff_ae_ae (mp.measurable hA)).mpr
    filter_upwards [hp,down W ν he'] with a ha e
    filter_upwards [ha,e] with ω hw ew using ew.mp hw
  filter_upwards [he',(project_mp W ν).quasiMeasurePreserving.ae h] with z e hz using e.mpr hz

theorem version {A : Type*} [MeasurableSpace A] [MeasurableSpace.CountablyGenerated A]
    {f : Sample W ν → A} (hf : Measurable f) :
    ∃ g : NoiseRecord × E → A, Measurable g ∧ f =ᵐ[law W ν] g ∘ input W ν := by
  let g : NoiseRecord × E → A := f
  have h : NullMeasurable g (base W ν) := hf
  exact ⟨_,h.aemeasurable.measurable_mk,h.aemeasurable.ae_eq_mk⟩

theorem slice_integral {f : Sample W ν → ℝ≥0∞} (hf : Measurable f) :
    AEMeasurable (fun a => ∫⁻ ω, f (slice W ν a ω) ∂P) ν ∧
    (∫⁻ a, ∫⁻ ω, f (slice W ν a ω) ∂P ∂ν) = ∫⁻ z, f z ∂law W ν := by
  obtain ⟨g,hg,he⟩ := version W ν hf
  let k := fun z : E × Ω => g (totalWhite W z.2,z.1)
  have hk : Measurable k := hg.comp (swap_mp W ν).measurable
  have ha : (fun a => ∫⁻ ω, f (slice W ν a ω) ∂P) =ᵐ[ν]
      (fun a => ∫⁻ ω, k (a,ω) ∂P) := by
    filter_upwards [down W ν he] with a h using lintegral_congr_ae h
  refine ⟨⟨_,hk.lintegral_prod_right',ha⟩,?_⟩
  rw [lintegral_congr_ae ha,← lintegral_prod k hk.aemeasurable,
    lintegral_congr_ae he]
  exact ((swap_mp W ν).lintegral_comp hg).trans ((project_mp W ν).lintegral_comp hg).symm

theorem slice_finite {f : Sample W ν → ℝ≥0∞} (hf : Measurable f)
    (hi : (∫⁻ z, f z ∂law W ν) ≠ ∞) :
    ∀ᵐ a ∂ν, (∫⁻ ω, f (slice W ν a ω) ∂P) < ∞ := by
  obtain ⟨hm,he⟩ := slice_integral W ν hf
  exact ae_lt_top' hm (he.trans_ne hi)

end DotCM.Mix
#check @DotCM.Mix.swap_mp
#print axioms DotCM.Mix.swap_mp
#check @DotCM.Mix.project_mp
#print axioms DotCM.Mix.project_mp
#check @DotCM.Mix.down
#print axioms DotCM.Mix.down
#check @DotCM.Mix.up
#print axioms DotCM.Mix.up
#check @DotCM.Mix.version
#print axioms DotCM.Mix.version
#check @DotCM.Mix.slice_integral
#print axioms DotCM.Mix.slice_integral
#check @DotCM.Mix.slice_finite
#print axioms DotCM.Mix.slice_finite
