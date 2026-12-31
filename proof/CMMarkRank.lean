import Unified.ClockTail
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! The mark coordinate F(z) on [1,c], c = 1+ε, computed from the
actual stable intensity. In particular no atom at a band endpoint
has to be removed by an additional conditioning assumption. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable (a : Index) {c u v z : ℝ}

def width (c : ℝ) := 1 - c ^ (-a.val)

def rank (c z : ℝ) := width a z / width a c

def unrank (c u : ℝ) := (1 - width a c * u) ^ ((-a.val)⁻¹)

def massUnit (c : ℝ) := coefficient a / a.val * width a c

theorem width_lt (hz : 0 < z) : width a z < 1 := sub_lt_self _
  (Real.rpow_pos_of_pos hz _)

theorem width_inc {y : ℝ} (hy : 0 < y) (h : y < z) :
    width a y < width a z := sub_lt_sub_left
  (Real.rpow_lt_rpow_of_neg hy h (neg_neg_of_pos (zero_lt_one.trans a.property.1))) _

theorem width_one : width a 1 = 0 := by simp [width]
theorem width_pos (hc : 1 < c) : 0 < width a c :=
  (width_one a).symm.trans_lt (width_inc a zero_lt_one hc)
theorem mass_pos (hc : 1 < c) : 0 < massUnit a c :=
  mul_pos (div_pos (coefficient_pos a) (zero_lt_one.trans a.property.1)) (width_pos a hc)

theorem rank_meas (c : ℝ) : Measurable (rank a c) := by unfold rank width; fun_prop
theorem unrank_meas (c : ℝ) : Measurable (unrank a c) := by unfold unrank; fun_prop

theorem rank_inc (hc : 1 < c) : StrictMonoOn (rank a c) (Ioi 0) := by
  intro x hx y _ h
  exact div_lt_div_of_pos_right (width_inc a hx h) (width_pos a hc)

theorem rank_one (c : ℝ) : rank a c 1 = 0 := by rw [rank,width_one,zero_div]
theorem rank_top (hc : 1 < c) : rank a c c = 1 := div_self (width_pos a hc).ne'

theorem rank_in (hc : 1 < c) (hz : z ∈ Icc 1 c) : rank a c z ∈ Icc 0 1 := by
  have h := (rank_inc a hc).monotoneOn
  have h0 : z ∈ Ioi (0:ℝ) := zero_lt_one.trans_le hz.1
  exact ⟨(rank_one a c).symm.trans_le (h (show (1:ℝ) ∈ Ioi 0 by simp) h0 hz.1),
    (h h0 (show c ∈ Ioi 0 from zero_lt_one.trans hc) hz.2).trans_eq (rank_top a hc)⟩

theorem rank_arg (hc : 1 < c) (hu : u ≤ 1) : 0 < 1 - width a c * u := by
  nlinarith [width_lt a (zero_lt_one.trans hc),width_pos a hc]

theorem unrank_pos (hc : 1 < c) (hu : u ≤ 1) : 0 < unrank a c u :=
  Real.rpow_pos_of_pos (rank_arg a hc hu) _

theorem rank_after (hc : 1 < c) (hu : u ≤ 1) : rank a c (unrank a c u) = u := by
  have ha := zero_lt_one.trans a.property.1
  rw [rank,div_eq_iff (width_pos a hc).ne',unrank]
  change 1 - ((1 - width a c * u) ^ ((-a.val)⁻¹)) ^ (-a.val) = _
  rw [Real.rpow_inv_rpow (rank_arg a hc hu).le (neg_ne_zero.mpr ha.ne')]
  ring

theorem unrank_after (hc : 1 < c) (hz : 0 < z) : unrank a c (rank a c z) = z := by
  have ha := zero_lt_one.trans a.property.1
  rw [unrank,rank,mul_div_cancel₀ _ (width_pos a hc).ne',width,sub_sub_cancel]
  exact Real.rpow_rpow_inv hz.le (neg_ne_zero.mpr ha.ne')

theorem unrank_in (hc : 1 < c) (hu : u ∈ Icc 0 1) : unrank a c u ∈ Icc 1 c := by
  have h := rank_inc a hc
  have h0 : unrank a c u ∈ Ioi 0 := unrank_pos a hc hu.2
  exact ⟨(h.le_iff_le (show (1:ℝ) ∈ Ioi 0 by simp) h0).mp (by rw [rank_one,rank_after a hc hu.2];exact hu.1),
    (h.le_iff_le h0 (show c ∈ Ioi 0 from zero_lt_one.trans hc)).mp (by rw [rank_after a hc hu.2,rank_top a hc];exact hu.2)⟩

theorem mark_interval (hz : 1 ≤ z) :
    marks a (Ioc 1 z) = ENNReal.ofReal (massUnit a z) := by
  have ha := zero_lt_one.trans a.property.1
  have h0 := zero_lt_one.trans_le hz
  rw [← Ioi_sdiff_Ioi, measure_sdiff (Ioi_subset_Ioi hz) nullMeasurableSet_Ioi
    (by rw [marks_above a h0]; finiteness),marks_above a zero_lt_one,
    marks_above a h0,← ENNReal.ofReal_sub _ (show 0 ≤ coefficient a / (a.val * z ^ a.val) by have := coefficient_pos a; positivity)]
  unfold massUnit width
  rw [Real.one_rpow,Real.rpow_neg h0.le]
  congr 1
  field_simp

theorem rank_fraction (hc : 1 < c) (hz : z ∈ Icc 1 c) :
    (marks a).real (Icc 1 z) / (marks a).real (Icc 1 c) = rank a c z := by
  have : NullSingletonClass (marks a) := by unfold marks;infer_instance
  have h0 : 0 ≤ width a z :=
    (width_one a).symm.trans_le (le_of_eq_or_lt (by
      rcases hz.1.eq_or_lt with h|h
      · exact Or.inl (congrArg (width a) h)
      · exact Or.inr (width_inc a zero_lt_one h)))
  have hp := div_pos (coefficient_pos a) (zero_lt_one.trans a.property.1)
  unfold Measure.real
  rw [measure_congr Ioc_ae_eq_Icc.symm,measure_congr (Ioc_ae_eq_Icc (a:=1) (b:=c)).symm,
    mark_interval a hz.1, mark_interval a hc.le, ENNReal.toReal_ofReal (show 0 ≤ massUnit a z from mul_nonneg hp.le h0),
    ENNReal.toReal_ofReal (mass_pos a hc).le]
  exact mul_div_mul_left _ _ hp.ne'

end DotCM.Gate
#check @DotCM.Gate.width_lt
#print axioms DotCM.Gate.width_lt
#check @DotCM.Gate.width_inc
#print axioms DotCM.Gate.width_inc
#check @DotCM.Gate.width_one
#print axioms DotCM.Gate.width_one
#check @DotCM.Gate.width_pos
#print axioms DotCM.Gate.width_pos
#check @DotCM.Gate.mass_pos
#print axioms DotCM.Gate.mass_pos
#check @DotCM.Gate.rank_meas
#print axioms DotCM.Gate.rank_meas
#check @DotCM.Gate.unrank_meas
#print axioms DotCM.Gate.unrank_meas
#check @DotCM.Gate.rank_inc
#print axioms DotCM.Gate.rank_inc
#check @DotCM.Gate.rank_one
#print axioms DotCM.Gate.rank_one
#check @DotCM.Gate.rank_top
#print axioms DotCM.Gate.rank_top
#check @DotCM.Gate.rank_in
#print axioms DotCM.Gate.rank_in
#check @DotCM.Gate.rank_arg
#print axioms DotCM.Gate.rank_arg
#check @DotCM.Gate.unrank_pos
#print axioms DotCM.Gate.unrank_pos
#check @DotCM.Gate.rank_after
#print axioms DotCM.Gate.rank_after
#check @DotCM.Gate.unrank_after
#print axioms DotCM.Gate.unrank_after
#check @DotCM.Gate.unrank_in
#print axioms DotCM.Gate.unrank_in
#check @DotCM.Gate.mark_interval
#print axioms DotCM.Gate.mark_interval
#check @DotCM.Gate.rank_fraction
#print axioms DotCM.Gate.rank_fraction
