import Unified.DotTakeover.TerminalInterval.Geometry
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Spatial averaging of the bad set. Only bounded indicators are passed
through Fubini. In particular a fixed-pole a.s. statement is never made
simultaneous in the pole. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
namespace Unified.TerminalInterval

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem low_mean {ν : Measure ℝ} [IsFiniteMeasure ν]
    {f : Ω → ℝ → ℝ} {b D : ℝ} (mf : Measurable (Function.uncurry f))
    (low : ∀ᵐ x ∂ν, P.real {w | f w x < b} ≤ D) :
    Integrable (fun w => ν.real {x | f w x < b}) P ∧
      (∫ w, ν.real {x | f w x < b} ∂P) ≤ ν.real univ * D := by
  let A := {p : Ω × ℝ | f p.1 p.2 < b}
  have ma : MeasurableSet A := measurableSet_lt mf measurable_const
  let g : Ω × ℝ → ℝ := A.indicator 1
  have i : Integrable g (P.prod ν) := (integrable_const (1 : ℝ)).indicator ma
  have a (w : Ω) : (∫ x, g (w,x) ∂ν) = ν.real {x | f w x < b} := by
    have m : MeasurableSet {x | f w x < b} := (measurable_const.prodMk measurable_id) ma
    exact integral_indicator_one m
  have d (x : ℝ) : (∫ w, g (w,x) ∂P) = P.real {w | f w x < b} := by
    have m : MeasurableSet {w | f w x < b} := (measurable_id.prodMk measurable_const) ma
    exact integral_indicator_one m
  simp_rw [← a]
  refine ⟨i.integral_prod_left, ?_⟩
  rw [integral_integral_swap (f := fun w x => g (w,x)) i]
  refine (integral_mono_ae i.integral_prod_right (integrable_const D)
    (low.mono fun x h => (d x).trans_le h)).trans_eq ?_
  rw [integral_const, smul_eq_mul]

private theorem good_mass {f : ℝ → ℝ} {I B : Set ℝ} {b : ℝ}
    {η : State} (he : η.toMeasure = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (mf : Measurable f) (mI : MeasurableSet I) (sub : I ⊆ B) (fin : volume I ≠ ∞)
    (hb : 0 ≤ b) :
    b * (volume.real I - (volume.restrict I).real {x | f x < b}) ≤ η.toMeasure.real B := by
  let L := {x | f x < b}
  have mL : MeasurableSet L := measurableSet_lt mf measurable_const
  let _ : IsFiniteMeasure (volume.restrict I) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr fin⟩
  have e : volume.real I - (volume.restrict I).real L = volume.real (Lᶜ ∩ I) := by
    rw [← measureReal_restrict_apply' mI, measureReal_compl mL, measureReal_restrict_apply_univ]
  change b * (volume.real I - (volume.restrict I).real L) ≤ _
  rw [e]
  have le : ENNReal.ofReal b * volume (Lᶜ ∩ I) ≤ η.toMeasure (Lᶜ ∩ I) := by
    rw [he, withDensity_apply _ (mL.compl.inter mI), ← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (mL.compl.inter mI)] with x hx
    exact ENNReal.ofReal_le_ofReal (le_of_not_gt hx.1)
  have hh := ENNReal.toReal_mono (measure_ne_top _ _) le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb] at hh
  exact hh.trans (measureReal_mono (inter_subset_right.trans sub))

theorem interval_cost {f : Ω → ℝ → ℝ} {Y : Ω → State} {I B : Set ℝ} {b D : ℝ}
    (mf : Measurable (Function.uncurry f))
    (hY : ∀ᵐ w ∂P, (Y w).toMeasure = volume.withDensity (fun x => ENNReal.ofReal (f w x)))
    (mI : MeasurableSet I) (sub : I ⊆ B) (fin : volume I ≠ ∞)
    (pos : 0 < volume.real I) (hb : 0 ≤ b)
    (low : ∀ x ∈ I, P.real {w | f w x < b} ≤ D)
    {E : Set Ω} (mE : MeasurableSet E)
    (rare : ∀ w ∈ E, (Y w).toMeasure.real B < b * (volume.real I / 2)) :
    P.real E ≤ 2 * D := by
  let ν := volume.restrict I
  let _ : IsFiniteMeasure ν :=
    ⟨by unfold ν; rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr fin⟩
  have hl : ∀ᵐ x ∂ν, P.real {w | f w x < b} ≤ D :=
    (ae_restrict_mem mI).mono low
  obtain ⟨hi, hv⟩ := low_mean mf hl
  have hn : ν.real univ = volume.real I := by
    unfold ν
    rw [measureReal_restrict_apply_univ]
  rw [hn] at hv
  have cmp : E.indicator (fun _ => volume.real I / 2) ≤ᵐ[P]
      fun w => ν.real {x | f w x < b} := by
    filter_upwards [hY] with w hw
    by_cases h : w ∈ E
    · rw [indicator_of_mem h]
      have mw : Measurable (f w) := mf.comp (measurable_const.prodMk measurable_id)
      have hx := (good_mass hw mw mI sub fin hb).trans_lt (rare w h)
      by_contra hn'
      have hx' : volume.real I / 2 ≤ volume.real I - ν.real {x | f w x < b} := by
        linarith
      exact hx.not_ge (mul_le_mul_of_nonneg_left hx' hb)
    · rw [indicator_of_notMem h]
      exact measureReal_nonneg
  have he := (integral_mono_ae ((integrable_const _).indicator mE) hi cmp).trans hv
  rw [integral_indicator_const _ mE, smul_eq_mul] at he
  apply le_of_mul_le_mul_left _ pos
  linarith only [he]

end Unified.TerminalInterval
