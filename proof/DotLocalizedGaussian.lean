import DotLocalizedHeat
import Mathlib.MeasureTheory.Measure.Sub

/-! Heat of the actual increment measure and a two-sided Gaussian tail. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open Unified Unified.Local16 Unified.Local16.Strong SheTheorem
open G23.JointLaw (Regular WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord white_meas cell)
open Group17.StableArray
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
noncomputable section
namespace DotIntegrals.Localized
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

def gap (p : States) : Measure ℝ := p.2.toMeasure - p.1.toMeasure

instance gap_finite (p : States) : IsFiniteMeasure (gap p) := by
  unfold gap
  infer_instance

theorem gap_add {p : States} (h : Along p.1 p.2) :
    gap p + p.1.toMeasure = p.2.toMeasure := Measure.sub_add_cancel_of_le h

theorem gap_mass {p : States} (h : Along p.1 p.2) (B : Set ℝ) :
    (gap p).real B = amount B p := by
  unfold amount
  rw [← gap_add h,measureReal_add_apply,add_sub_cancel_right]

theorem Located.support {A : Set ℝ} (u : Located A) (ha : MeasurableSet A) :
    ∀ᵐ x ∂gap u.p, x ∈ A := by
  apply ae_iff.mpr
  exact Measure.sub_apply_eq_zero_of_restrict_le_restrict u.outside.symm.le ha.compl

def heatOn (s : ℝ≥0) (B : Set ℝ) (x : ℝ) : ℝ :=
  ∫ y in B, heatKernel s (x-y)

theorem heatOn_meas (s : ℝ≥0) (hs : 0 < s) (B : Set ℝ) : Measurable (heatOn s B) := by
  have k : Measurable (fun z : ℝ × ℝ => heatKernel s (z.1-z.2)) :=
    (continuous_heatKernel (NNReal.coe_pos.mpr hs)).measurable.comp
      (measurable_fst.sub measurable_snd)
  exact (k.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict B)).measurable

theorem heatOn_int (s : ℝ≥0) (hs : 0 < s) (B : Set ℝ) (p : States) :
    Integrable (heatOn s B) (gap p) := by
  have ht := NNReal.coe_pos.mpr hs
  refine (integrable_const (1:ℝ)).mono' (heatOn_meas s hs B).aestronglyMeasurable ?_
  filter_upwards with x
  have hn : 0 ≤ heatOn s B x := integral_nonneg fun _ => heatKernel_nonneg _ _
  rw [Real.norm_eq_abs,abs_of_nonneg hn]
  exact (integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun y =>
    heatKernel_nonneg s (x-y))) (integrable_heatKernel_sub ht x)).trans_eq
      (integral_heatKernel_sub ht x)

/-- Compare with two shifted kernels. This retains the factor 1/(2s)
in the Gaussian exponent without a slack in the variance. -/
theorem gaussian_shift {s : ℝ} (hs : 0 < s) (x y d : ℝ) (h : d ≤ |x-y|) (hd : 0 ≤ d) :
    heatKernel s (x-y) ≤ Real.exp (-(d^2)/(2*s)) *
      (heatKernel s (x+d-y) + heatKernel s (x-d-y)) := by
  have aux (z : ℝ) (hz : z^2+d^2 ≤ (x-y)^2) :
      heatKernel s (x-y) ≤ Real.exp (-(d^2)/(2*s)) * heatKernel s z := by
    simp only [heatKernel,ite_eq_left hs]
    rw [mul_left_comm (Real.exp _),← Real.exp_add,← add_div]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (by positivity)))
      (by positivity)
  rcases le_abs.mp h with h1|h1
  · refine (aux (x-d-y) ?_).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (heatKernel_nonneg _ _)) (Real.exp_pos _).le)
    nlinarith only [mul_nonneg hd (sub_nonneg.mpr h1)]
  · refine (aux (x+d-y) ?_).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (heatKernel_nonneg _ _)) (Real.exp_pos _).le)
    nlinarith only [mul_nonneg hd (sub_nonneg.mpr h1)]

theorem heatOn_tail {s : ℝ≥0} (hs : 0 < s) {B : Set ℝ} (hb : MeasurableSet B)
    (x d : ℝ) (hd : 0 ≤ d) (sep : ∀ y ∈ B, d ≤ |x-y|) :
    heatOn s B x ≤ 2 * Real.exp (-(d^2)/(2*(s:ℝ))) := by
  have ht := NNReal.coe_pos.mpr hs
  let C := Real.exp (-(d^2)/(2*(s:ℝ)))
  let F := fun y => C * (heatKernel s (x+d-y) + heatKernel s (x-d-y))
  have hi : Integrable F := ((integrable_heatKernel_sub ht (x+d)).add
    (integrable_heatKernel_sub ht (x-d))).const_mul _
  have hn (y) : 0 ≤ F y := mul_nonneg (Real.exp_pos _).le
    (add_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _))
  calc
    _ ≤ ∫ y in B, F y := by
      apply integral_mono_ae (integrable_heatKernel_sub ht x).integrableOn hi.integrableOn
      filter_upwards [ae_restrict_mem hb] with y hy
      exact gaussian_shift ht x y d (sep y hy) hd
    _ ≤ ∫ y, F y := integral_mono_measure Measure.restrict_le_self (ae_of_all _ hn) hi
    _ = _ := by
      unfold F C
      rw [integral_const_mul,integral_add (integrable_heatKernel_sub ht _)
        (integrable_heatKernel_sub ht _),integral_heatKernel_sub ht,integral_heatKernel_sub ht]
      ring

theorem tail_mean {s : ℝ≥0} (hs : 0 < s) {A B : Set ℝ} (ha : MeasurableSet A)
    (hb : MeasurableSet B) (d : ℝ) (hd : 0 ≤ d)
    (sep : ∀ x ∈ A, ∀ y ∈ B, d ≤ |x-y|) (u : Located A) :
    (∫ x, heatOn s B x ∂gap u.p) ≤
      (2 * Real.exp (-(d^2)/(2*(s:ℝ)))) * amount univ u.p := by
  let C := 2 * Real.exp (-(d^2)/(2*(s:ℝ)))
  calc
    _ ≤ ∫ _x, C ∂gap u.p := by
      apply integral_mono_ae (heatOn_int s hs B _) (integrable_const _)
      filter_upwards [u.support ha] with x hx
      exact heatOn_tail hs hb x d hd (sep x hx)
    _ = _ := by rw [integral_const,smul_eq_mul,gap_mass u.ord,mul_comm]

end DotIntegrals.Localized
end
