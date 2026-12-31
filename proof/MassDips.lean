import MassLikelihood
import Unified.Local16.RealProjection

/-! The original mass law and each downward crossing estimate, including
all intermediate real times. No hypothesis on the path after time 2. -/
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory SheTheorem Unified Unified.Couple
open scoped NNReal ENNReal
namespace SHEUnified.DC30
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω} {d : ℝ}

theorem Likelihood.prob (h : Likelihood P F X Y d) : IsProbabilityMeasure (massLaw P X Y d) := by
  rw [law_eq]
  exact Local16.Bias.probability h.mart h.nn h.initial 2

theorem Likelihood.dip (h : Likelihood P F X Y d) {s r : ℝ}
    (h0 : 0 ≤ s) (hs : s ≤ 2) (hr : 0 ≤ r) :
    (massLaw P X Y d).real {ω | ∃ t ∈ Icc s 2, size X Y ω t < r * size X Y ω s} ≤ r := by
  have hs' : s.toNNReal ≤ 2 := by
    apply NNReal.coe_le_coe.mp
    simpa [Real.coe_toNNReal _ h0] using hs
  haveI := h.prob
  have hv : massLaw P X Y d {ω | ∃ t ∈ Icc s 2, size X Y ω t < r * size X Y ω s} ≤
      ENNReal.ofReal r := by
    have hb := Local16.Bias.passage h.mart h.nn h.rc hs' MeasurableSet.univ hr
    rw [← law_eq,univ_inter,measure_univ,mul_one] at hb
    refine (measure_mono ?_).trans hb
    rintro ω ⟨t,ht,hm⟩
    have ht' : t.toNNReal ≤ 2 := by
      apply NNReal.coe_le_coe.mp
      rw [Real.coe_toNNReal _ (h0.trans ht.1)]
      exact_mod_cast ht.2
    refine ⟨t.toNNReal,⟨Real.toNNReal_mono ht.1,ht'⟩,?_⟩
    rw [ratioTwo,ratioTwo,min_eq_left ht',min_eq_left hs',Local16.ratio,Local16.ratio,
      ← mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right h.pos).mpr hm
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hv).trans_eq (ENNReal.toReal_ofReal hr)

theorem start_bounds (J i : ℕ) (hi : i ≤ J) : 0 ≤ start J i ∧ start J i ≤ 2 := by
  have h := scale_anti (Nat.zero_le i)
  rw [scale_eq 0] at h
  norm_num at h
  exact ⟨sub_nonneg.mpr (scale_anti hi),by unfold start; linarith [scale_pos J]⟩

theorem Likelihood.dips (h : Likelihood P F X Y d) (J : ℕ) (p : ℝ) {r : ℝ} (hr : 0 < r) :
    (massLaw P X Y d).real {ω | ∃ t ∈ Icc (0:ℝ) 2, size X Y ω t < r * size X Y ω 0} ≤ r ∧
    ∀ i ≤ J, (massLaw P X Y d).real (DC30.dip J p r (size X Y) i) ≤ r * rate p i :=
  ⟨h.dip le_rfl (by norm_num) hr.le,fun i hi =>
    h.dip (start_bounds J i hi).1 (start_bounds J i hi).2
      (mul_nonneg hr.le (Real.exp_pos _).le)⟩

theorem Likelihood.nonzero (h : Likelihood P F X Y d) {s : ℝ≥0} (hs : s ≤ 2) :
    ∀ᵐ ω ∂massLaw P X Y d, ratioTwo X Y d s ω ≠ 0 := by
  let A := {ω | ratioTwo X Y d s ω = 0}
  have ha : MeasurableSet[F s] A := (h.mart.1 _).measurable (measurableSet_singleton 0)
  have hi : ∫ ω in A, ratioTwo X Y d s ω ∂P = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun ω hw => hw
  rw [law_eq,ae_iff]
  change Local16.Bias.law P (ratioTwo X Y d) 2 {ω | ¬ratioTwo X Y d s ω ≠ 0} = 0
  simp only [not_not]
  rw [Local16.Bias.event h.mart h.nn hs ha,hi,ENNReal.ofReal_zero]

end SHEUnified.DC30
end
#check SHEUnified.DC30.Likelihood.dips
#print axioms SHEUnified.DC30.Likelihood.dips
#check SHEUnified.DC30.Likelihood.nonzero
#print axioms SHEUnified.DC30.Likelihood.nonzero
