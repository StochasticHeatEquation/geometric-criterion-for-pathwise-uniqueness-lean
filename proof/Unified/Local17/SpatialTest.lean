import Unified.Local17.ZoomRead
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Pull back the compact spatial test in the Gaussian weak equation.
The time Jacobian cancels the second derivative factor. -/
open MeasureTheory ProbabilityTheory SheTheorem Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Zoom

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0}

open Physical (FM focus powerIndex)
open Gaussian
variable {f : ℝ → ℝ}

def pullTest (T : ℝ≥0) (x : ℝ) (f : ℝ → ℝ) (z : ℝ) :=
  f ((Real.sqrt T)⁻¹ * (z-x))

theorem isTest (hT : 0 < T) (x : ℝ) (hf : IsTest f) : IsTest (pullTest T x f) := by
  refine ⟨hf.1.comp (by fun_prop : ContDiff ℝ _ (fun z => (Real.sqrt T)⁻¹*(z-x))),?_⟩
  have b := hf.2.comp_smul (G₀:=ℝ) (c:=(Real.sqrt T)⁻¹) (by positivity)
  unfold pullTest
  simp only [sub_eq_add_neg]
  exact b.comp_homeomorph (Homeomorph.addRight (-x))

theorem pull_deriv (T : ℝ≥0) (x : ℝ) (f : ℝ → ℝ) :
    deriv (pullTest T x f) = fun z => (Real.sqrt T)⁻¹ * pullTest T x (deriv f) z := by
  funext z
  exact (deriv_comp_sub_const (fun a => f ((Real.sqrt T)⁻¹*a)) x z).trans
    (deriv_comp_mul_left _ f _)

theorem pull_second (T : ℝ≥0) (x : ℝ) (f : ℝ → ℝ) :
    deriv (deriv (pullTest T x f)) = fun z => (T:ℝ)⁻¹ * pullTest T x (deriv (deriv f)) z := by
  funext z
  rw [pull_deriv,deriv_const_mul_field,pull_deriv,← mul_assoc,← sq,inv_pow,
    Real.sq_sqrt (NNReal.coe_nonneg _)]

theorem pair_change (hT : 0 < T) (k x : ℝ) (μ : FM) (hf : Continuous f) :
    pair (focus T k x μ) f = (T:ℝ)^(-k-1/2) * pair μ (pullTest T x f) := by
  change (∫ z, f z ∂(ENNReal.ofReal ((T:ℝ)^(-k-1/2)) •
    (μ : Measure ℝ).map (fun z => (z-x)/Real.sqrt T))) = _
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    integral_map (by fun_prop) hf.aestronglyMeasurable]
  simp only [pair,pullTest,div_eq_inv_mul]

theorem time_integral (hT : 0 < T) (b : ℝ)
    (hi : IntegrableOn f (Ioc 0 ((T:ℝ)*b))) :
    IntegrableOn (fun s => (T:ℝ)*f (T*s)) (Ioc 0 b) ∧
    (∫ s in Ioc (0:ℝ) b, (T:ℝ)*f (T*s)) = ∫ s in Ioc 0 ((T:ℝ)*b), f s := by
  have ht := NNReal.coe_pos.mpr hT
  have m : Measurable (fun s : ℝ => (T:ℝ)*s) := by fun_prop
  have e : (fun s : ℝ => (T:ℝ)*s) ⁻¹' Ioc 0 ((T:ℝ)*b) = Ioc 0 b := by
    ext s; simp [mem_Ioc,mul_pos_iff_of_pos_left ht,mul_le_mul_iff_right₀ ht]
  have a := Measure.restrict_map (μ:=(volume : Measure ℝ)) m
    (measurableSet_Ioc (a:=0) (b:=(T:ℝ)*b))
  rw [e,Real.map_volume_mul_left ht.ne',abs_of_pos (inv_pos.mpr ht),Measure.restrict_smul] at a
  have j : Integrable f ((volume.restrict (Ioc 0 b)).map (fun s : ℝ => (T:ℝ)*s)) := by
    rw [← a]
    exact hi.smul_measure ENNReal.ofReal_ne_top
  refine ⟨(j.comp_measurable m).const_mul _,?_⟩
  rw [integral_const_mul,← integral_map m.aemeasurable j.aestronglyMeasurable,
    ← a,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    mul_inv_cancel_left₀ ht.ne']

omit m in
theorem drift_change (hT : 0 < T) (k x : ℝ) {X : Paths.Process Ω} {w : Ω}
    (hf : IsTest f) (t : ℝ≥0)
    (hi : IntegrableOn (drift X (pullTest T x f) w) (Ioc 0 ((T*t:ℝ≥0):ℝ))) :
    IntegrableOn (drift (process T k x X) f w) (Ioc 0 (t:ℝ)) ∧
    (∫ s in Ioc (0:ℝ) (t:ℝ), drift (process T k x X) f w s) =
      (T:ℝ)^(-k-1/2) * ∫ s in Ioc (0:ℝ) ((T*t:ℝ≥0):ℝ), drift X (pullTest T x f) w s := by
  rw [NNReal.coe_mul] at hi ⊢
  obtain ⟨i,e⟩ := time_integral hT t hi
  have a : drift (process T k x X) f w =ᵐ[volume.restrict (Ioc (0:ℝ) (t:ℝ))]
      fun s => (T:ℝ)^(-k-1/2) * ((T:ℝ) * drift X (pullTest T x f) w (T*s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have mc := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf.1).2).2.continuous
    rw [drift,process,pair_change hT k x _ mc,drift,time_coe T hs.1.le,pull_second,
      pair,pair,integral_const_mul,mul_inv_cancel_left₀ (NNReal.coe_pos.mpr hT).ne']
  refine ⟨(i.const_mul _).congr a.symm,?_⟩
  rw [integral_congr_ae a,integral_const_mul,e]

end Unified.Local17.Zoom

#check Unified.Local17.Zoom.pullTest
#print axioms Unified.Local17.Zoom.pullTest
#check Unified.Local17.Zoom.isTest
#print axioms Unified.Local17.Zoom.isTest
#check Unified.Local17.Zoom.pull_deriv
#print axioms Unified.Local17.Zoom.pull_deriv
#check Unified.Local17.Zoom.pull_second
#print axioms Unified.Local17.Zoom.pull_second
#check Unified.Local17.Zoom.pair_change
#print axioms Unified.Local17.Zoom.pair_change
#check Unified.Local17.Zoom.time_integral
#print axioms Unified.Local17.Zoom.time_integral
#check Unified.Local17.Zoom.drift_change
#print axioms Unified.Local17.Zoom.drift_change
