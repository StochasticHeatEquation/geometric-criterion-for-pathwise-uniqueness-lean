import K3Complete
import K3Mass
import Unified.BridgeSolution
import Unified.ConvObservation

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local19 Unified.Local19.AbsorptionSign Unified.Stable
open scoped NNReal ENNReal
namespace SHEUnified.K3.Cut
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    {F : Filtration ℝ≥0 m} {a : Index} {γ : ℝ} {μ : FiniteMeasure ℝ} {f : AbsorptionSign.Test}
    {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem raw_integrable (path : Paths.PathData P F a.val μ X u) (b d : ℝ≥0) :
    ∀ᵐ w ∂P, Integrable (fun p : ℝ≥0 × ℝ => (u p.1 w p.2 : ℝ)) (base b d) := by
  let T := b+d
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have ht : MeasurePreserving NNReal.toReal (time.restrict (Ioc 0 T))
      (volume.restrict (Ioc (0:ℝ) T)) := by
    refine ⟨he.measurable,?_⟩
    have e : NNReal.toReal ⁻¹' Ioc (0:ℝ) (T:ℝ) = Ioc 0 T := by ext s; simp
    rw [← e, ← Measure.restrict_map he.measurable measurableSet_Ioc,
      time, he.map_comap, NNReal.range_coe, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (show Ioc (0:ℝ) (T:ℝ) ⊆ Ici 0 from fun _ hx => hx.1.le)]
  have hh := ht.prod (MeasurePreserving.id (volume : Measure ℝ))
  filter_upwards [Conv.field_integrable path] with w hw
  have h := hh.integrable_comp_of_integrable ((hw T).mono_measure (show Clock.spaceTime T ≤ volume by
    rw [Conv.spaceTime_eq]; exact Measure.restrict_le_self))
  refine Integrable.mono_measure ?_ (Measure.prod_mono
    (Measure.restrict_mono (show Ioc b (b+d) ⊆ Ioc 0 T from Ioc_subset_Ioc_left bot_le) (le_refl time)) (le_refl volume))
  apply h.congr
  have ae : ∀ᵐ p ∂(time.restrict (Ioc 0 T)).prod (volume : Measure ℝ), p.1 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ae] with p hp
  simp [Conv.field,indicator_of_mem,mem_Ioc.mp hp,hp.1,hp.2]

theorem source_test (b d : ℝ≥0) (hg : γ ∈ Ioo (0:ℝ) 1) (sf : HasCompactSupport (⇑f))
    {U : ℝ≥0 × ℝ → ℝ} (mu : Measurable U) (nu : ∀ p, 0 ≤ U p)
    (iu : Integrable U (base b d)) : Integrable (fun p => f p.2 * U p ^ γ) (base b d) := by
  haveI : IsFiniteMeasure (time.restrict (Ioc b (b+d))) :=
    ⟨by rw [Measure.restrict_apply_univ,duration]; exact ENNReal.ofReal_lt_top⟩
  let J := tsupport (⇑f)
  have mj : MeasurableSet J := (isClosed_tsupport _).measurableSet
  letI : IsFiniteMeasure (volume.restrict J) := ⟨by rw [Measure.restrict_apply_univ]; exact sf.measure_lt_top⟩
  have k : Integrable (J.indicator fun _ => (1:ℝ)) volume :=
    (integrable_indicator_iff mj).mpr (integrable_const _)
  have m : Measurable (fun p => f p.2 * U p ^ γ) :=
    (f.continuous.measurable.comp measurable_snd).mul (mu.pow_const γ)
  refine (((k.comp_snd (time.restrict (Ioc b (b+d)))).add iu).const_mul ‖f‖).mono'
    m.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  change ‖f p.2 * U p ^ γ‖ ≤ ‖f‖ * (J.indicator (fun _ => (1:ℝ)) p.2 + U p)
  by_cases h : p.2 ∈ J
  · rw [indicator_of_mem h,norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg (nu p) _)]
    refine mul_le_mul (f.norm_coe_le_norm p.2) ?_ (Real.rpow_nonneg (nu p) _) (norm_nonneg _)
    rcases le_total (U p) 1 with w|w
    · exact (Real.rpow_le_one (nu p) w hg.1.le).trans (le_add_of_nonneg_right (nu p))
    · exact (Real.rpow_le_rpow_of_exponent_le w hg.2.le).trans (by
        rw [Real.rpow_one]; exact le_add_of_nonneg_left zero_le_one)
  · have hz : f p.2 = 0 := by_contra fun hn => h (subset_tsupport _ hn)
    rw [hz,zero_mul,norm_zero,indicator_of_notMem h,zero_add]
    exact mul_nonneg (norm_nonneg _) (nu p)


#print axioms raw_integrable
#print axioms source_test
end SHEUnified.K3.Cut