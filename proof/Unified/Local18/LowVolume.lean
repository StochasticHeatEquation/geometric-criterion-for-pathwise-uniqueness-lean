import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
A spatial average replaces pointwise tests on a deterministic mesh.
A zero in [-1,1] costs at least δ of low-height volume on [-2,2]
unless the Hölder coefficient is at least δ^(-ζ). Consequently an
almost-everywhere pointwise descent bound suffices, with no simultaneous
choice of a terminal version on all spatial points.
-/
noncomputable section
open MeasureTheory Set

namespace Unified.Local18

abbrev spatial : Measure ℝ := volume.restrict (Icc (-2 : ℝ) 2)

def lowVolume (f : ℝ → ℝ) : ℝ := spatial.real {x | f x < 1}

def modulusBound (ζ J : ℝ) (f : ℝ → ℝ) : Prop :=
  0 ≤ J ∧ ∀ x ∈ Icc (-2 : ℝ) 2, ∀ y ∈ Icc (-2 : ℝ) 2,
    |f x - f y| ≤ J * |x - y| ^ ζ

theorem zero_cost {δ ζ J : ℝ} {f : ℝ → ℝ}
    (hd : 0 < δ) (hd' : δ ≤ 1) (hz : 0 < ζ) (hm : modulusBound ζ J f)
    (zero : ∃ z ∈ Icc (-1 : ℝ) 1, f z = 0) :
    1 ≤ J * δ ^ ζ + lowVolume f / δ := by
  by_cases large : 1 ≤ J * δ ^ ζ
  · exact large.trans (le_add_of_nonneg_right (div_nonneg measureReal_nonneg hd.le))
  obtain ⟨z, ⟨hl, hu⟩, he⟩ := zero
  have zi : z ∈ Icc (-2 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have sub : Icc z (z + δ) ⊆ {x | f x < 1} ∩ Icc (-2 : ℝ) 2 := by
    rintro x ⟨hx, hx'⟩
    have xi : x ∈ Icc (-2 : ℝ) 2 := ⟨by linarith, by linarith⟩
    have b := hm.2 x xi z zi
    rw [he, sub_zero, abs_of_nonneg (sub_nonneg.mpr hx)] at b
    refine ⟨(le_abs_self _).trans_lt (b.trans_lt (lt_of_le_of_lt ?_ (lt_of_not_ge large))), xi⟩
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr hx)
      (by linarith) hz.le) hm.1
  have v : δ ≤ lowVolume f := by
    rw [lowVolume, spatial, measureReal_restrict_apply' measurableSet_Icc]
    have e : volume.real (Icc z (z + δ)) = δ := by
      rw [Real.volume_real_Icc_of_le (by linarith), add_sub_cancel_left]
    exact e.symm.trans_le (measureReal_mono sub
      ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top).ne)
  exact (one_le_div hd).mpr v |>.trans (le_add_of_nonneg_left
    (mul_nonneg hm.1 (Real.rpow_nonneg hd.le _)))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ → ℝ} {J : Ω → ℝ} {E : Set Ω} {D δ ζ : ℝ}

theorem mean_low_volume (mf : Measurable (Function.uncurry f))
    (low : ∀ᵐ x ∂spatial, P.real {w | f w x < 1} ≤ D) :
    Integrable (fun w => lowVolume (f w)) P ∧
      (∫ w, lowVolume (f w) ∂P) ≤ 4 * D := by
  let A := {p : Ω × ℝ | f p.1 p.2 < 1}
  have ma : MeasurableSet A := measurableSet_lt mf measurable_const
  let g : Ω × ℝ → ℝ := A.indicator 1
  have i : Integrable g (P.prod spatial) := (integrable_const (1 : ℝ)).indicator ma
  have a (w : Ω) : (∫ x, g (w,x) ∂spatial) = lowVolume (f w) := by
    have m : MeasurableSet {x | f w x < 1} := (measurable_const.prodMk measurable_id) ma
    exact integral_indicator_one m
  have b (x : ℝ) : (∫ w, g (w,x) ∂P) = P.real {w | f w x < 1} := by
    have m : MeasurableSet {w | f w x < 1} := (measurable_id.prodMk measurable_const) ma
    exact integral_indicator_one m
  simp_rw [← a]
  refine ⟨i.integral_prod_left, ?_⟩
  rw [integral_integral_swap (f := fun w x => g (w,x)) i]
  refine (integral_mono_ae i.integral_prod_right (integrable_const D)
    (low.mono fun x h => (b x).trans_le h)).trans_eq ?_
  rw [integral_const, smul_eq_mul, spatial, measureReal_restrict_apply_univ,
    Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

/-- E need only imply a zero a.s. This accommodates an ordered coupling
where E is read from the larger solution and f from the smaller one. -/
theorem hit_by_low_volume (hd : 0 < δ) (hd' : δ ≤ 1) (hz : 0 < ζ)
    (me : MeasurableSet E) (mf : Measurable (Function.uncurry f)) (ij : Integrable J P)
    (hm : ∀ᵐ w ∂P, modulusBound ζ (J w) (f w))
    (zero : ∀ᵐ w ∂P, w ∈ E → ∃ z ∈ Icc (-1 : ℝ) 1, f w z = 0)
    (low : ∀ᵐ x ∂spatial, P.real {w | f w x < 1} ≤ D) :
    P.real E ≤ (∫ w, J w ∂P) * δ ^ ζ + (4 * D) / δ := by
  obtain ⟨iv, hv⟩ := mean_low_volume mf low
  have h : E.indicator (1 : Ω → ℝ) ≤ᵐ[P]
      fun w => J w * δ ^ ζ + lowVolume (f w) / δ := by
    filter_upwards [hm, zero] with w hw he
    by_cases e : w ∈ E
    · rw [indicator_of_mem e]
      exact zero_cost hd hd' hz hw (he e)
    rw [indicator_of_notMem e]
    exact add_nonneg (mul_nonneg hw.1 (Real.rpow_nonneg hd.le _))
      (div_nonneg measureReal_nonneg hd.le)
  rw [← integral_indicator_one me]
  refine (integral_mono_ae ((integrable_const (1 : ℝ)).indicator me)
    ((ij.mul_const _).add (iv.div_const _)) h).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (ij.mul_const _) (iv.div_const _), integral_mul_const, integral_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hv hd.le)

end Unified.Local18
