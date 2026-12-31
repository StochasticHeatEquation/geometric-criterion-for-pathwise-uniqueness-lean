import TimeIBP8
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
open Unified.Theory08
variable (P : Gen.Par)

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
def gate (τ : Ω → ℝ) (G : ℝ → Ω → ℝ) (t : ℝ) (outcome : Ω) :=
  if t < τ outcome then G t outcome else 0
theorem gated_primitive (τ : Ω → ℝ) (G : ℝ → Ω → ℝ) (t : ℝ) (outcome : Ω) :
    (∫ s in Ioc 0 t, gate τ G s outcome) = ∫ s in Ioc 0 (min t (τ outcome)), G s outcome := by
  have e : (fun s => gate τ G s outcome) = (Iio (τ outcome)).indicator (fun s => G s outcome) := by
    funext s
    simp [gate,Set.indicator]
  have h : Iio (τ outcome) ∩ Ioo 0 t = Ioo 0 (min t (τ outcome)) := by
    ext r
    simp only [mem_inter_iff,mem_Iio,mem_Ioo,lt_min_iff]
    tauto
  rw [e,integral_Ioc_eq_integral_Ioo,integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio,h,integral_Ioc_eq_integral_Ioo]

theorem stopped_time_ibp {T : ℝ} (hT : 0 ≤ T) (τ : Ω → ℝ)
    (φ dφ : ℝ → ℝ) (F G : ℝ → Ω → ℝ)
    (d : ∀ t ∈ Icc 0 T, HasDerivAt φ (dφ t) t) (z0 : φ 0 = 0) (zt : φ T = 0)
    (hi : Integrable dφ (clockVol T))
    (hg : Integrable (Function.uncurry (gate τ G)) ((clockVol T).prod ν))
    (st : ∀ t ∈ Ioc 0 T, (∫ outcome, F (min t (τ outcome)) outcome ∂ν) - (∫ outcome, F 0 outcome ∂ν) =
      ∫ outcome, (∫ s in Ioc 0 (min t (τ outcome)), G s outcome) ∂ν) :
    (∫ t, dφ t * (∫ outcome, F (min t (τ outcome)) outcome ∂ν) ∂clockVol T) =
      -(∫ t, φ t * (∫ outcome, gate τ G t outcome ∂ν) ∂clockVol T) := by
  refine time_transfer hT φ dφ _ _ (∫ outcome, F 0 outcome ∂ν) d z0 zt hi hg.integral_prod_left ?_
  intro t ht
  have hle : clockVol t ≤ clockVol T :=
    Measure.restrict_mono_set _ (fun y hy => ⟨hy.1,hy.2.trans ht.2⟩)
  have gl : Integrable (Function.uncurry (gate τ G)) ((clockVol t).prod ν) :=
    hg.mono_measure (Measure.prod_mono hle le_rfl)
  rw [add_comm,← sub_eq_iff_eq_add,st t ht,integral_integral_swap (f := gate τ G) gl]
  exact integral_congr_ae (Eventually.of_forall (fun outcome => (gated_primitive τ G t outcome).symm))

theorem gate_measurable {τ : Ω → ℝ} {G : ℝ → Ω → ℝ}
    (ht : Measurable τ) (hg : Measurable (Function.uncurry G)) :
    Measurable (Function.uncurry (gate τ G)) := by
  exact Measurable.ite (measurableSet_lt measurable_fst (ht.comp measurable_snd)) hg measurable_const
#print axioms stopped_time_ibp
end Gen.Par