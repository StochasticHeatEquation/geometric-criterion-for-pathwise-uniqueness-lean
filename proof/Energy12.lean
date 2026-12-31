import Physical12
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
open Unified.Theory08
variable (P : Gen.Par)

open ProbabilityTheory
namespace Physical
variable {Ω : Type} [MeasurableSpace Ω]

theorem stop_bound {T τ C : ℝ} {f : ℝ → ℝ} (ht : τ ∈ Icc 0 T)
    (hc : 0 ≤ C) (hi : Integrable f (clockVol T))
    (bd : ∀ t ∈ Ico 0 τ, (∫ s in Ioc 0 t, f s) ≤ C) :
    (∫ s in Ioc 0 τ, f s) ≤ C := by
  rcases ht.1.eq_or_lt with h|h
  · simp [← h,hc]
  have tt := ht.1.trans ht.2
  have int : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le tt).mpr hi
  have cc := intervalIntegral.continuousOn_primitive_interval' int left_mem_uIcc
  rw [uIcc_of_le tt] at cc
  have conv : Tendsto (fun x => ∫ s in (0:ℝ)..x, f s) (𝓝[<] τ)
      (𝓝 (∫ s in (0:ℝ)..τ, f s)) := by
    apply (cc τ ht).tendsto.mono_left
    apply le_inf nhdsWithin_le_nhds
    apply le_principal_iff.mpr
    exact mem_of_superset (Ico_mem_nhdsLT h) (fun _ hx => ⟨hx.1,hx.2.le.trans ht.2⟩)
  rw [← intervalIntegral.integral_of_le h.le]
  apply le_of_tendsto conv
  filter_upwards [Ico_mem_nhdsLT h] with t ht'
  rw [intervalIntegral.integral_of_le ht'.1]
  exact bd t ht'

theorem stop_energy (μ : Measure Ω) [IsProbabilityMeasure μ] (T C : ℝ)
    (τ : Ω → ℝ) (F : ℝ → Ω → ℝ)
    (mt : Measurable τ) (mf : Measurable (Function.uncurry F)) (hc : 0 ≤ C)
    (bound : ∀ᵐ o ∂μ, τ o ∈ Icc 0 T ∧ Integrable (fun s => F s o) (clockVol T) ∧
      (∀ s ∈ Ico 0 (τ o), (∫ t in Ioc 0 s, |F t o|) ≤ C)) :
    Integrable (Function.uncurry (gate τ F)) (ST μ T) := by
  have hg := gate_measurable mt mf
  refine (integrable_prod_iff' hg.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [bound] with o ho
    have e : (fun s => Function.uncurry (gate τ F) (s,o)) =
        (Iio (τ o)).indicator (fun s => F s o) := by
      funext t
      simp [gate,Set.indicator]
    rw [e]
    exact ho.2.1.indicator measurableSet_Iio
  · have m := hg.norm.stronglyMeasurable.integral_prod_left' (μ := clockVol T)
    refine (integrable_const C).mono' m.aestronglyMeasurable ?_
    filter_upwards [bound] with o ho
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    have e : (fun s => ‖Function.uncurry (gate τ F) (s,o)‖) =
        fun s => gate τ (fun s u => |F s u|) s o := by
      funext t
      simp [gate,Real.norm_eq_abs,apply_ite abs]
    have h := gated_primitive τ (fun s u => |F s u|) T o
    rw [min_eq_right ho.1.2] at h
    rw [e]
    exact h.trans_le (stop_bound ho.1 hc ho.2.1.abs ho.2.2)
#print axioms stop_bound
#print axioms stop_energy
end Physical
end Gen.Par
