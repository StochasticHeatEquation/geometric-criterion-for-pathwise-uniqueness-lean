import L14Increment.PhysicalLimit
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Driven SHEClosed.Joint SHEClosed.Conditional
namespace SHEUnified.L14Increment
open Tight Local17.Physical PathSpace L14Amplitude Group12.Increment Marked
set_option synthInstance.maxSize 1200
set_option maxHeartbeats 1200000

namespace TimeRead

abbrev PlaneR := ℝ × ℝ
abbrev PlaneN := ℝ≥0 × ℝ
abbrev times (t : ℝ≥0) := (volume : Measure ℝ).restrict (Ioc 0 (t:ℝ))

def valR (g : Sample) : PlaneR → ℝ := PathSpace.value g
def valN (g : Sample) (p : PlaneN) := g p.1 p.2

theorem clock_preserves (t : ℝ≥0) :
    MeasurePreserving (Prod.map NNReal.toReal (id : ℝ → ℝ)) (slab t) (Clock.spaceTime t) := by
  have e := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have pre : NNReal.toReal ⁻¹' Ioc (0:ℝ) (t:ℝ) = Ioc 0 t := by ext s; simp
  let m := ((volume : Measure ℝ).comap NNReal.toReal).restrict (Ioc 0 t)
  have mp : MeasurePreserving NNReal.toReal m (times t) := by
    refine ⟨e.measurable,?_⟩
    unfold m times
    rw [← pre, ← Measure.restrict_map e.measurable measurableSet_Ioc, e.map_comap,
      NNReal.range_coe, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (show Ioc (0:ℝ) (t:ℝ) ⊆ Ici 0 from fun _ hx => hx.1.le)]
  have : IsFiniteMeasure m := by
    constructor
    have ht := measure_lt_top (times t) univ
    rw [← mp.map_eq,Measure.map_apply mp.measurable MeasurableSet.univ,preimage_univ] at ht
    exact ht
  exact mp.prod (MeasurePreserving.id (volume : Measure ℝ))

theorem valN_meas {g : Sample} (h : Valid g) : Measurable (valN g) := by
  have l := h.borel.comp (show Measurable (Prod.map NNReal.toReal (id : ℝ → ℝ)) by
    exact (NNReal.continuous_coe.measurable.prodMap measurable_id))
  unfold valN
  simpa only [Function.comp_def,Prod.map_fst,Prod.map_snd,Real.toNNReal_coe,id_eq] using l

theorem one {g : Sample} (h : Valid g) (t : ℝ≥0) : MemLp (valR g) 1 (Clock.spaceTime t) := by
  obtain ⟨n,hn⟩ := exists_nat_ge (t:ℝ)
  exact (h.one n).mono_measure (sub_strip hn)

theorem two {g : Sample} (h : Valid g) (t : ℝ≥0) : MemLp (valR g) 2 (Clock.spaceTime t) := by
  obtain ⟨n,hn⟩ := exists_nat_ge (t:ℝ)
  exact (h.two n).mono_measure (sub_strip hn)

theorem valR_meas {g : Sample} (h : Valid g) : Measurable (valR g) :=
  NNReal.continuous_coe.measurable.comp h.borel

theorem mass_real {g : Sample} (h : Valid g) (t : ℝ≥0) :
    Integrable (fun z => valR g z + valR g z ^ 2) (Clock.spaceTime t) :=
  (memLp_one_iff_integrable.mp (one h t)).add (two h t).integrable_sq

theorem mass_int {g : Sample} (h : Valid g) (t : ℝ≥0) :
    Integrable (fun z => mass (valN g z)) (slab t) := by
  refine ((clock_preserves t).integrable_comp_of_integrable (mass_real h t)).congr ?_
  filter_upwards with z
  simp [valR,PathSpace.value,valN,L14Amplitude.mass]

theorem mass_eq {g : Sample} (h : Valid g) (t : ℝ≥0) :
    (∫ z, mass (valN g z) ∂slab t) =
      ‖(one h t).toLp _‖ + ‖(two h t).toLp _‖ ^ 2 := by
  have e := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have he : MeasurableEmbedding (Prod.map NNReal.toReal (id : ℝ → ℝ)) :=
    e.prodMap MeasurableEmbedding.id
  calc
    _ = ∫ z, valR g z + valR g z ^ 2 ∂Clock.spaceTime t := by
      rw [← (clock_preserves t).integral_comp he]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp [valR,PathSpace.value,valN,L14Amplitude.mass]
    _ = _ := by
      rw [integral_add (memLp_one_iff_integrable.mp (one h t)) (two h t).integrable_sq,
        L1.norm_eq_integral_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
      congr 1
      · apply integral_congr_ae
        filter_upwards [(one h t).coeFn_toLp] with z hz
        rw [hz,Real.norm_of_nonneg (show 0 ≤ valR g z from NNReal.coe_nonneg _)]
      · apply integral_congr_ae
        filter_upwards [(two h t).coeFn_toLp] with z hz
        rw [hz,real_inner_self_eq_norm_sq,
          Real.norm_of_nonneg (show 0 ≤ valR g z from NNReal.coe_nonneg _)]

end TimeRead
end SHEUnified.L14Increment
