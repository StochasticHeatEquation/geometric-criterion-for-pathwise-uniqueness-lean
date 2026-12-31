import Actual.PathSpace
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.PathSpace
open Limit

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω}

theorem zero_valid : Valid 0 :=
  ⟨measurable_const,fun _ => MemLp.zero,fun _ => MemLp.zero⟩

def encode (g : Sample) : Space := by
  classical
  exact if h : Valid g then ⟨embed h,g,h,rfl⟩ else ⟨embed zero_valid,0,zero_valid,rfl⟩

theorem encode_read {g : Sample} (hg : Valid g) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), read (encode g) t.toNNReal =ᵐ[volume] g t.toNNReal := by
  have he (n : ℕ) : value (read (encode g)) =ᵐ[Clock.spaceTime n] value g := by
    refine (first (encode g) n).symm.trans ?_
    have hg' : encode g = (⟨embed hg,g,hg,rfl⟩ : Space) := by
      classical
      exact dite_eq_left hg
    rw [hg']
    exact (hg.one n).coeFn_toLp
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  filter_upwards [ae_all_iff.mpr (fun n : ℕ =>
    (ae_restrict_iff' measurableSet_Ioc).mp (Measure.ae_ae_of_ae_prod (he n)))] with t ht ht'
  obtain ⟨n,hn⟩ := exists_nat_ge t
  filter_upwards [ht n ⟨ht',by simpa using hn⟩] with y hy
  exact NNReal.eq hy

def path (v : Paths.Field Ω) (ω : Ω) := encode (slices v ω)

theorem path_rep (hv : ∀ᵐ ω ∂P, Valid (slices v ω)) : represents P read (path v) v :=
  hv.mono fun _ hw => encode_read hw

theorem limit_rep (hv : Paths.PredictableField F.predictable v)
    (hl : LocalField P v) : represents P read (path v) v := by
  apply path_rep
  filter_upwards [hl] with ω hw
  have hm : Measurable fun z : Plane => v z.1.toNNReal ω z.2 :=
    (SHEClosed.Weighted.field_measurable F hv).comp (measurable_const.prodMk measurable_id)
  have hd : Measurable (value (slices v ω)) := NNReal.continuous_coe.measurable.comp hm
  refine ⟨hm,fun n => memLp_one_iff_integrable.mpr ⟨hd.aestronglyMeasurable,?_⟩,fun n => ?_⟩
  · unfold HasFiniteIntegral
    simpa only [value,slices,NNReal.eNorm_eq,SHEClosed.Weighted.field] using (hw n).1
  · apply (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mpr
    refine ⟨(hd.norm.pow_const _).aestronglyMeasurable,?_⟩
    unfold HasFiniteIntegral
    simpa only [value,slices,Real.norm_of_nonneg (NNReal.coe_nonneg _),← NNReal.coe_pow,
      NNReal.eNorm_eq,ENNReal.coe_pow,SHEClosed.Weighted.field] using (hw n).2

end SHEClosed.Actual.PathSpace
