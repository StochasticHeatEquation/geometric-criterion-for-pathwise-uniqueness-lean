import Unified.ResolveTransportMean
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Approximation of one-sided time averages in the exponential time law.
The polynomial coefficients are chosen without reference to any process. -/
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
noncomputable section
namespace Unified.Resolve.Decode

def x (s : ℝ) := exp (-s)
theorem mx : Measurable x := measurable_id.neg.exp
def ν := (volume.restrict (Ioi (0:ℝ))).withDensity (fun s => ENNReal.ofReal (x s))
instance : IsProbabilityMeasure ν where
  measure_univ := by
    rw [ν,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    unfold x
    rw [
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
        (ae_of_all _ fun _ => (exp_pos _).le),integral_exp_neg_Ioi]
    simp

theorem integral_ν (f : ℝ → ℝ) :
    (∫ s, f s ∂ν) = ∫ s in Ioi (0:ℝ), x s * f s := by
  rw [ν,integral_withDensity_eq_integral_toReal_smul mx.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [x,ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]

theorem x_range : ∀ᵐ s ∂ν, x s ∈ Icc (0:ℝ) 1 := by
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem measurableSet_Ioi)] with s hs
  exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt hs))⟩

theorem int_x (n : ℕ) : Integrable (fun s => x s ^ n) ν := by
  refine Integrable.of_bound (mx.pow_const n).aestronglyMeasurable 1 ?_
  filter_upwards [x_range] with s hs
  rw [Real.norm_of_nonneg (pow_nonneg hs.1 n)]
  exact pow_le_one₀ hs.1 hs.2

theorem int_poly (p : Polynomial ℝ) : Integrable (fun s => p.eval (x s)) ν := by
  simp_rw [Polynomial.eval_eq_sum_range]
  exact integrable_finsetSum _ fun n _ => (int_x n).const_mul _

def window (t h : ℝ) := (Ioc t (t+h)).indicator (fun _ => exp t / h)

theorem mw (t h : ℝ) : Measurable (window t h) :=
  measurable_const.indicator measurableSet_Ioc

theorem iw (t h : ℝ) : Integrable (window t h) ν :=
  (integrable_const _).indicator measurableSet_Ioc

theorem approx (t : ℝ) {h : ℝ} (hh : 0 < h) : ∃ p : Polynomial ℝ,
    (∫ s, ‖window t h s - p.eval (x s)‖ ∂ν) ≤ h := by
  let f := fun y : ℝ => window t h (-log y)
  have hm : Measurable f := (mw t h).comp measurable_id.log.neg
  have hi : Integrable f (ν.map x) := by
    apply (integrable_map_measure hm.aestronglyMeasurable mx.aemeasurable).mpr
    simpa [Function.comp_def,f,x] using iw t h
  obtain ⟨g,hg,hgi⟩ := hi.exists_boundedContinuous_integral_sub_le (half_pos hh)
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g g.continuous.continuousOn
    (h/2) (half_pos hh)
  refine ⟨p,?_⟩
  rw [integral_map (f:=fun y => ‖f y - g y‖) mx.aemeasurable (hm.sub g.continuous.measurable).norm.aestronglyMeasurable] at hg
  simp only [f,x,Real.log_exp,neg_neg] at hg
  have hg' := hgi.comp_measurable mx
  have hI : Integrable (fun s => ‖window t h s - g (x s)‖) ν := ((iw t h).sub hg').norm
  refine le_trans (b:=∫ s, ‖window t h s - g (x s)‖ + h/2 ∂ν)
    (integral_mono_ae (((iw t h).sub (int_poly p)).norm) (hI.add (integrable_const _)) ?_) ?_
  · filter_upwards [x_range] with s hs
    apply (norm_sub_le_norm_sub_add_norm_sub _ (g (x s)) _).trans
    exact add_le_add_right (by rw [norm_sub_rev,Real.norm_eq_abs]; exact (hp _ hs).le) _
  rw [integral_add hI (integrable_const _)]
  simp
  unfold x
  simp only [Real.norm_eq_abs] at hg
  linarith

end Unified.Resolve.Decode
