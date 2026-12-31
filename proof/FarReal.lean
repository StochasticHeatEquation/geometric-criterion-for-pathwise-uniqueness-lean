import FarWeighted
open MeasureTheory Filter Set Group06.Disjoint
open scoped ENNReal NNReal
noncomputable section
namespace FarPair
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K C c h : ℝ}
variable (e f : Label P F q H a K C c h) {v : ℝ≥0}

theorem real_cost (hh : 0 < h) {D : ℝ} (hd : 0 ≤ D)
    (hc : pairMean e f ≤ ENNReal.ofReal D * massMean e f) :
    (∫ z, e.b z * f.b z * e.I z * f.I z ∂P) ≤ D * ∫ z, e.b z * f.w z * e.M 2 z ∂P := by
  have h2 : (2:ℝ≥0) ∈ Icc e.t 2 := ⟨e.time,le_rfl⟩
  have hb (d : Label P F q H a K C c h) : ∀ᵐ z ∂P, 0 ≤ d.b z ∧ d.b z ≤ 1 := by
    filter_upwards [d.wb] with z hz
    exact ⟨div_nonneg hz.1 (by positivity), (div_le_one (by positivity : 0 < h^a)).mpr hz.2⟩
  have bm (d : Label P F q H a K C c h) : Measurable d.b :=
    (d.wm.mono (F.le d.t) le_rfl).div_const _
  have hi : Integrable (e.M 2) P := e.mart.integrable ⟨2,h2⟩
  have hir : Integrable (fun z => e.b z * f.w z * e.M 2 z) P := by
    refine (hi.const_mul (h^a)).mono' (((bm e).mul (f.wm.mono (F.le f.t) le_rfl)).aestronglyMeasurable.mul
      hi.aestronglyMeasurable) ?_
    filter_upwards [hb e,f.wb,e.mn 2 h2] with z he hf hm
    have hw := mul_nonneg he.1 hf.1
    rw [Real.norm_of_nonneg (mul_nonneg hw hm)]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hf.1 he.2).trans hf.2) hm
  have eq : massMean e f = ENNReal.ofReal (∫ z, e.b z * f.w z * e.M 2 z ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hir (by
      filter_upwards [hb e,f.wb,e.mn 2 h2] with z he hf hm
      exact mul_nonneg (mul_nonneg he.1 hf.1) hm)]
    apply lintegral_congr_ae
    filter_upwards [hb e,f.wb] with z he hf
    unfold pos
    rw [ENNReal.ofReal_mul (mul_nonneg he.1 hf.1),ENNReal.ofReal_mul he.1]
  have hr := integral_nonneg_of_ae (μ:=P) (f:=fun z => e.b z * f.w z * e.M 2 z) (by
    filter_upwards [hb e,f.wb,e.mn 2 h2] with z he hf hm
    exact mul_nonneg (mul_nonneg he.1 hf.1) hm)
  rw [eq, ← ENNReal.ofReal_mul hd] at hc
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hd hr)).mp
  refine le_trans ?_ hc
  have hii : Integrable (fun z => e.b z * f.b z * e.I z * f.I z) P := by
    refine (integrable_const (μ:=P) (1:ℝ)).mono'
      ((((bm e).mul (bm f)).mul e.im).mul f.im).aestronglyMeasurable ?_
    filter_upwards [hb e,hb f,e.ib,f.ib] with z he hf ie jf
    rcases ie with ie|ie <;> rcases jf with jf|jf <;> simp [ie,jf]
    rw [abs_of_nonneg he.1,abs_of_nonneg hf.1]
    exact (mul_le_of_le_one_right he.1 hf.2).trans he.2
  rw [ofReal_integral_eq_lintegral_ofReal hii (by
    filter_upwards [hb e,hb f,e.ib,f.ib] with z he hf ie jf
    exact mul_nonneg (mul_nonneg (mul_nonneg he.1 hf.1) (by rcases ie with h|h <;> rw [h] <;> norm_num))
      (by rcases jf with h|h <;> rw [h] <;> norm_num))]
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [hb e,hb f,e.ib] with z he hf ie
  have hI : 0 ≤ e.I z := by rcases ie with h|h <;> rw [h] <;> norm_num
  unfold pos
  rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg he.1 hf.1) hI),
    ENNReal.ofReal_mul (mul_nonneg he.1 hf.1), ENNReal.ofReal_mul he.1]

#print axioms real_cost
end FarPair
