import Unified.ConvKernel
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Row and column estimates for the time-ordered heat operator on the
whole L² space. No mass condition on the initial data is needed. -/
open MeasureTheory Filter Set Topology SheTheorem Unified.Conv
open scoped ENNReal NNReal
noncomputable section
namespace Unified.Local16.Volterra

abbrev Plane := ℝ × ℝ

def kernel (T : ℝ≥0) (p q : Plane) :=
  if p.1 < (T:ℝ) then convolutionKernel p.1 p.2 q else 0

theorem nn (T : ℝ≥0) (p q : Plane) : 0 ≤ kernel T p q := by
  unfold kernel convolutionKernel
  split_ifs <;> first | exact heatKernel_nonneg _ _ | exact le_rfl

theorem meas (T : ℝ≥0) : Measurable (Function.uncurry (kernel T)) := by
  unfold Function.uncurry kernel convolutionKernel heatKernel
  exact Measurable.ite (measurableSet_lt measurable_fst.fst measurable_const)
    (Measurable.ite ((measurableSet_lt (measurable_const (a := (0:ℝ))) measurable_snd.fst).inter
      (measurableSet_lt measurable_snd.fst measurable_fst.fst))
      (Measurable.ite (measurableSet_lt measurable_const
        (measurable_fst.fst.sub measurable_snd.fst)) (by fun_prop) measurable_const)
        measurable_const) measurable_const

theorem slice_mass {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∫⁻ y, ENNReal.ofReal (heatKernel t (x-y))) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel_sub ht x)
    (ae_of_all _ fun y => heatKernel_nonneg _ _), integral_heatKernel_sub ht,ENNReal.ofReal_one]

theorem row (T : ℝ≥0) (p : Plane) :
    (∫⁻ q, ENNReal.ofReal (kernel T p q)) ≤ ENNReal.ofReal T := by
  have hm : Measurable (kernel T p) :=
    (meas T).comp (measurable_prodMk_left (x := p))
  rw [Measure.volume_eq_prod ℝ ℝ,lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  trans ∫⁻ t : ℝ, (Ioo (0:ℝ) T).indicator (fun _ => (1:ℝ≥0∞)) t
  · apply lintegral_mono
    intro t
    by_cases h : p.1 < (T:ℝ) ∧ 0 < t ∧ t < p.1
    · rw [indicator_of_mem (show t ∈ Ioo (0:ℝ) T from ⟨h.2.1,h.2.2.trans h.1⟩)]
      simpa only [kernel,convolutionKernel,ite_eq_left h.1,ite_eq_left h.2]
        using (slice_mass (sub_pos.mpr h.2.2) p.2).le
    · have hz (y) : kernel T p (t,y) = 0 := by
        unfold kernel convolutionKernel
        split_ifs <;> simp_all
      simp [hz]
  · rw [lintegral_indicator measurableSet_Ioo,setLIntegral_const,one_mul,Real.volume_Ioo,sub_zero]

theorem column (T : ℝ≥0) (q : Plane) :
    (∫⁻ p, ENNReal.ofReal (kernel T p q)) ≤ ENNReal.ofReal T := by
  have hm : Measurable (fun p => kernel T p q) :=
    (meas T).comp (measurable_id.prodMk (measurable_const (a := q)))
  rw [Measure.volume_eq_prod ℝ ℝ,lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  trans ∫⁻ t : ℝ, (Ioo (0:ℝ) T).indicator (fun _ => (1:ℝ≥0∞)) t
  · apply lintegral_mono
    intro t
    by_cases h : t < (T:ℝ) ∧ 0 < q.1 ∧ q.1 < t
    · rw [indicator_of_mem (show t ∈ Ioo (0:ℝ) T from ⟨h.2.1.trans h.2.2,h.1⟩)]
      have he (x : ℝ) : kernel T (t,x) q = heatKernel (t-q.1) (q.2-x) := by
        simp only [kernel,convolutionKernel,ite_eq_left h.1,ite_eq_left h.2]
        rw [← neg_sub q.2 x,heatKernel_neg]
      simp_rw [he]
      exact (slice_mass (sub_pos.mpr h.2.2) q.2).le
    · have hz (x) : kernel T (t,x) q = 0 := by
        unfold kernel convolutionKernel
        split_ifs <;> simp_all
      simp [hz]
  · rw [lintegral_indicator measurableSet_Ioo,setLIntegral_const,one_mul,Real.volume_Ioo,sub_zero]

end Unified.Local16.Volterra
