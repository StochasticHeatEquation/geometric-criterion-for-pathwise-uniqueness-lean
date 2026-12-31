import Unified.ResolveTilt

open MeasureTheory Set Filter Real
open scoped Topology ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Resolve
variable {Ω : Type*}

theorem charge_eq (u : Paths.Field Ω) (a j : ℝ) (f : Probe) (r : ℝ) (t : ℝ≥0) (ω : Ω) :
    charge u a j f r t ω =
      ∫ s in Ioc 0 t, price u a j f r s ω ∂((volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ)) := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hpre : NNReal.toReal ⁻¹' Ioc (0:ℝ) (t:ℝ) = Ioc 0 t := by ext s; simp
  let g := fun s : ℝ => price u a j f r s.toNNReal ω
  have h := he.integral_map (μ:=((volume : Measure ℝ).comap NNReal.toReal).restrict (Ioc 0 t)) g
  rw [← hpre, ← Measure.restrict_map he.measurable measurableSet_Ioc,he.map_comap,
    NNReal.range_coe, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (show Ioc (0:ℝ) (t:ℝ) ⊆ Ici 0 from fun _ hx => hx.1.le)] at h
  simpa only [g,hpre,charge,Real.toNNReal_coe] using h

theorem Probe.flow_cont (f : Probe) : Continuous (fun p : ℝ × ℝ => (f.flow p.1).f p.2) :=
  (Mild.heat_cont f.f).comp ((continuous_fst.sqrt.pow 2).prodMk continuous_snd)

theorem price_nonneg (u : Paths.Field Ω) (a j : ℝ) (f : Probe) (r : ℝ) (t : ℝ≥0) (ω : Ω) :
    0 ≤ price u a j f r t ω :=
  integral_nonneg fun x => mul_nonneg (rpow_nonneg ((f.flow _).pos x) _)
    (rpow_nonneg (NNReal.coe_nonneg _) _)

end Unified.Resolve
