import Unified.Local17.ScaledGenerator
/- Source replay 24c8b2aa ScaledTime, with Local17's focus and exponent. -/

/- Convert the scaled occupation comparison to an ordinary time Laplace
transform on a bounded interval. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory Unified.Resolve
open scoped Topology NNReal ENNReal BoundedContinuousFunction
namespace Unified.Local17.Rescale
open Physical (focus)

variable {s T l : ℝ}

theorem timeChange (hs : 0 < s) (T : ℝ) {f : ℝ → ℝ} (mf : Measurable f) :
    (∫ t in Ioc (0:ℝ) T, f (s*t)) = s⁻¹ * ∫ t in Ioc (0:ℝ) (s*T), f t := by
  have m : Measurable (fun t : ℝ => s*t) := by fun_prop
  have e : (fun t : ℝ => s*t) ⁻¹' Ioc 0 (s*T) = Ioc 0 T := by
    ext t
    simp [mem_Ioc,mul_pos_iff_of_pos_left hs,mul_le_mul_iff_right₀ hs]
  have a := Measure.restrict_map (μ:=(volume : Measure ℝ)) m
    (measurableSet_Ioc (a:=0) (b:=s*T))
  rw [e,Real.map_volume_mul_left hs.ne',abs_of_pos (inv_pos.mpr hs),Measure.restrict_smul] at a
  rw [← integral_map m.aemeasurable mf.aestronglyMeasurable,← a,
    integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]

theorem discountChange (hs : 0 < s) (T l : ℝ) {m : ℝ → ℝ} (hm : Measurable m) :
    (∫ t in Ioc (0:ℝ) T, Real.exp (-l*t)*m (s*t)) =
      s⁻¹ * ∫ t in Ioc (0:ℝ) (s*T), Real.exp (-(l/s)*t)*m t := by
  have mf : Measurable (fun t => Real.exp (-(l/s)*t)*m t) := by fun_prop
  rw [← timeChange hs T mf]
  simp_rw [show ∀ t, -(l/s)*(s*t) = -l*t by intro; field_simp]

theorem boundedDiscount {m : ℝ → ℝ} (hm : Measurable m) (b : ∀ t, |m t| ≤ 1)
    (hl : 0 < l) (T : ℝ) :
    IntegrableOn (fun t => Real.exp (-l*t)*m t) (Ioc 0 T) volume := by
  refine (integrableOn_const (C:=(1:ℝ)) (measure_Ioc_lt_top.ne)).mono'
    (show Measurable (fun t => Real.exp (-l*t)*m t) by fun_prop).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hl.le) ht.1.le))).trans (b _)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : ℝ} {X : Paths.Process Ω} {ξ : Ω → State} {u : Paths.Field Ω}

theorem marginalIntegral (path : Shift.RandomPaths P F a ξ X u) (g : Probe) (U : ℝ≥0) (l : ℝ) :
    g.result (occupation P X U l) =
      ∫ t in Ioc (0:ℝ) (U:ℝ), Real.exp (-l*t)*marginal P X g.f t := by
  rw [occupation_result path]
  simp_rw [marginal_eq path g.pos]
  rfl

theorem scaledIntegral (path : Shift.RandomPaths P F a ξ X u)
    (hs : 0 < s) (ht : 0 < T) (l k x : ℝ) (g : Probe) :
    g.result (rescaledLaw s k x (occupation P X (s*T).toNNReal (l/s))) =
      ∫ t in Ioc (0:ℝ) T, Real.exp (-l*t)*marginal P X (pull hs k x g).f (s*t) := by
  rw [resultRescaled hs,marginalIntegral path,Real.coe_toNNReal _ (by positivity),
    discountChange hs T l (marginal_measurable path (pull hs k x g).pos)]

theorem speedRight (path : Shift.RandomPaths P F a ξ X u) (hs : 0 < s) (g : Probe) (t : ℝ) :
    ContinuousWithinAt (fun r => marginal P X g.f (s*r)) (Ici t) t := by
  exact (marginal_right path g.pos (s*t)).comp
    (show ContinuousWithinAt (fun r => s*r) (Ici t) t by fun_prop)
    (fun _ h => mul_le_mul_of_nonneg_left h hs.le)

end Unified.Local17.Rescale

#check Unified.Local17.Rescale.timeChange
#print axioms Unified.Local17.Rescale.timeChange
#check Unified.Local17.Rescale.discountChange
#print axioms Unified.Local17.Rescale.discountChange
#check Unified.Local17.Rescale.boundedDiscount
#print axioms Unified.Local17.Rescale.boundedDiscount
#check Unified.Local17.Rescale.marginalIntegral
#print axioms Unified.Local17.Rescale.marginalIntegral
#check Unified.Local17.Rescale.scaledIntegral
#print axioms Unified.Local17.Rescale.scaledIntegral
#check Unified.Local17.Rescale.speedRight
#print axioms Unified.Local17.Rescale.speedRight
