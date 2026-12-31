import MassDips

/-! A pointwise bound on the actual clipped logarithmic increment. On
the zero-denominator set, null under the biased law, use value 1 to
obtain the affine lower bound without any absolute continuity reversal. -/
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory SheTheorem Unified Unified.Couple
open scoped NNReal ENNReal
namespace SHEUnified.DC30

def clippedLog (K a b : ℝ) := if a = 0 then (1:ℝ) else min K (Real.log (b/a))

theorem capped_lower {a b K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 1 ≤ K) :
    b - a ≤ b * clippedLog K a b := by
  by_cases h : a = 0
  · simp [clippedLog,h]
  by_cases j : b = 0
  · simp [j,ha]
  have hp := lt_of_le_of_ne ha (Ne.symm h)
  have hq := lt_of_le_of_ne hb (Ne.symm j)
  rw [clippedLog,ite_eq_right h,← div_le_iff₀' hq]
  refine le_min ?_ ?_
  · rw [div_le_iff₀ hq]
    nlinarith
  · have hl := Real.log_le_sub_one_of_pos (div_pos hp hq)
    rw [Real.log_div h j] at hl
    rw [Real.log_div j h,sub_div,div_self j]
    linarith

theorem capped_upper {a b K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 1 ≤ K) :
    b * clippedLog K a b ^ 2 ≤ K^2 * b + 4 * a := by
  by_cases h : a = 0
  · rw [clippedLog,ite_eq_left h,one_pow,mul_one,h,mul_zero,add_zero]
    exact le_mul_of_one_le_left hb (by nlinarith)
  by_cases j : b = 0
  · simp [j,ha]
  have hp := lt_of_le_of_ne ha (Ne.symm h)
  have hq := lt_of_le_of_ne hb (Ne.symm j)
  by_cases hnn : 0 ≤ clippedLog K a b
  · have hc : clippedLog K a b ≤ K := by rw [clippedLog,ite_eq_right h]; exact min_le_left _ _
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hc 2) hb).trans
      (by rw [mul_comm]; linarith)
  have hneg : -clippedLog K a b ≤ 2 * Real.sqrt (a/b) := by
    have hr := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (div_pos hp hq))
    rw [Real.log_sqrt (div_pos hp hq).le,Real.log_div h j] at hr
    rw [clippedLog,ite_eq_right h,Real.log_div j h,neg_le]
    exact le_min (by linarith [Real.sqrt_nonneg (a/b)]) (by linarith)
  have he := pow_le_pow_left₀ (neg_nonneg.mpr (le_of_not_ge hnn)) hneg 2
  rw [neg_sq,mul_pow,Real.sq_sqrt (div_pos hp hq).le] at he
  refine (mul_le_mul_of_nonneg_left he hb).trans ?_
  rw [mul_left_comm,mul_div_cancel₀ _ j]
  nlinarith [mul_nonneg (sq_nonneg K) hb]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω} {d : ℝ}
    {s t : ℝ≥0} {K : ℝ}

def inc (K : ℝ) (X Y : Paths.Process Ω) (d : ℝ) (s t : ℝ≥0) (ω : Ω) :=
  clippedLog K (ratioTwo X Y d s ω) (ratioTwo X Y d t ω)

omit [IsProbabilityMeasure P] in
theorem Likelihood.inc_meas (h : Likelihood P F X Y d) (hs : s ≤ t) (K : ℝ) :
    Measurable[F t] (inc K X Y d s t) := by
  have ha := (h.mart.1 s).measurable.mono (F.mono hs) le_rfl
  have hb := (h.mart.1 t).measurable
  exact Measurable.ite (ha (measurableSet_singleton 0)) measurable_const
    (measurable_const.min (hb.div ha).log)

theorem Likelihood.mean (h : Likelihood P F X Y d) {t : ℝ≥0} (ht : t ≤ 2) :
    (∫ ω, ratioTwo X Y d t ω ∂P) = 1 := by
  have := h.prob
  have he := Local16.real_project h.mart h.nn ht MeasurableSet.univ
    (measurable_const (a := (1:ℝ)))
  rw [← law_eq] at he
  simpa using he.symm

theorem Likelihood.inc_second (h : Likelihood P F X Y d) (hs : s ≤ t) (ht : t ≤ 2)
    (hk : 1 ≤ K) :
    MemLp (inc K X Y d s t) 2 (massLaw P X Y d) ∧
    (∫ ω, inc K X Y d s t ω ^ 2 ∂massLaw P X Y d) ≤ K^2 + 4 := by
  have hi := (h.inc_meas hs K).pow_const (2:ℕ)
  have h1 := (h.mart.1 t).measurable.mono (F.le _) le_rfl
  have h2 := hi.mono (F.le _) le_rfl
  have hu := ((h.mart.integrable t).const_mul (K^2)).add ((h.mart.integrable s).const_mul 4)
  have he : ∀ᵐ ω ∂P, ratioTwo X Y d t ω * inc K X Y d s t ω ^ 2 ≤
      K ^ 2 * ratioTwo X Y d t ω + 4 * ratioTwo X Y d s ω :=
    h.nn.mono fun _ hw => capped_upper (hw s) (hw t) hk
  have hb : Integrable (fun ω => ratioTwo X Y d t ω * inc K X Y d s t ω ^ 2) P := by
    refine hu.mono' (h1.mul h2).aestronglyMeasurable ?_
    filter_upwards [he,h.nn] with ω hw hz
    rw [Real.norm_of_nonneg (mul_nonneg (hz t) (sq_nonneg _))]
    exact hw
  constructor
  · apply (memLp_two_iff_integrable_sq ((h.inc_meas hs K).mono (F.le t) le_rfl).aestronglyMeasurable).mpr
    refine ⟨h2.aestronglyMeasurable,?_⟩
    have hf : Measurable[F t] (fun ω => ENNReal.ofReal ‖inc K X Y d s t ω ^ 2‖) := by
      let : MeasurableSpace Ω := F t
      exact hi.norm.ennreal_ofReal
    rw [hasFiniteIntegral_iff_norm,law_eq,Local16.Bias.project h.mart h.nn ht hf]
    have hm := hb.2
    rw [hasFiniteIntegral_iff_norm] at hm
    refine lt_of_eq_of_lt ?_ hm
    refine lintegral_congr_ae ?_
    filter_upwards [h.nn] with ω hw
    rw [norm_mul,Real.norm_of_nonneg (hw t),ENNReal.ofReal_mul (hw t)]
  · have hp := Local16.real_project h.mart h.nn ht MeasurableSet.univ hi
    rw [← law_eq,setIntegral_univ,setIntegral_univ] at hp
    rw [hp]
    refine (integral_mono_ae hb hu he).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add ((h.mart.integrable t).const_mul (K^2)) ((h.mart.integrable s).const_mul 4),
      integral_const_mul,integral_const_mul,h.mean ht,h.mean (hs.trans ht)]
    norm_num

end SHEUnified.DC30
end
#check SHEUnified.DC30.capped_lower
#print axioms SHEUnified.DC30.capped_lower
#check SHEUnified.DC30.capped_upper
#print axioms SHEUnified.DC30.capped_upper
#check SHEUnified.DC30.Likelihood.inc_second
#print axioms SHEUnified.DC30.Likelihood.inc_second
