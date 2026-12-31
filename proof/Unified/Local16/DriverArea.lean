import Unified.Local16.LogClock
import Unified.Compensator
import Unified.Local16.LaplaceBound

/-! The Laplace area for a positive scalar stable driver is exactly
the amplitude clock times the stable power of the parameter. -/
open MeasureTheory ProbabilityTheory Set Filter Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {I : ℝ≥0 → Ω → ℝ} {H : Ω → ℝ≥0 → ℝ → ℝ} {c : ℝ}

theorem driver_area (hc : 0 ≤ c) (hn : ∀ ω s y, 0 ≤ H ω s y)
    (hh : ∀ ω, Measurable (fun p : Point => H ω p.1 p.2.1 * p.2.2))
    (hi : Compensated D (fun z => c * driver H z) I) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, area a (fun z => c * driver H z) T ω =
      c ^ a.val * (amplitudeClock a H 0 T ω).toReal := by
  let g := fun z => c * driver H z
  have hg (z) : 0 ≤ g z := mul_nonneg hc (mul_nonneg (hn _ _ _) (le_max_right ..))
  have hm : Measurable psi := by unfold psi; fun_prop
  have hf := hm.comp (measurable_const.mul measurable_id : Measurable (fun z : ℝ => c*z))
  obtain ⟨hf₁,hf₂⟩ := laplace_compensator a hc
  filter_upwards [hi.localCost T] with ω hw
  have hs : IntegrableOn (fun p => psi (g (ω,p))) (before T) (intensity a) :=
    ⟨(hm.comp (hi.predictable.measurable.comp
      (measurable_prodMk_left (x := ω)))).aestronglyMeasurable,
      hasFiniteIntegral_iff_eNorm.mpr (lt_of_le_of_lt
        (lintegral_mono (fun p => psi_cost (hg (ω,p)))) hw)⟩
  have he := scaled_mark_clock a (f := fun z => psi (c*z)) hf (by simp) hf₁
    (fun _ _ => psi_nonneg _) ω T (hn ω) (hh ω)
  have hj : (∫ z, psi (c*z) ∂marks a) = c ^ a.val := hf₂
  rw [hj] at he
  change (∫ p in before T, psi (g (ω,p)) ∂intensity a) = _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => psi_nonneg _)) hs.1]
  have hz : ∀ᵐ p ∂intensity a, 0 < p.2.2 :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae (marks_pos a))
  have h := lintegral_congr_ae (μ := (intensity a).restrict (before T))
    (f := fun p => ENNReal.ofReal (psi (g (ω,p))))
    (g := fun p => ENNReal.ofReal (psi (c * (H ω p.1 p.2.1 * p.2.2))))
    ((ae_restrict_of_ae hz).mono fun p hp => by simp [g,driver,max_eq_left hp.le])
  rw [h,he,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg hc _)]

end Unified.Local16
