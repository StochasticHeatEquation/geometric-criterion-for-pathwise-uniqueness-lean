import DotBias6.Translate

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open Unified.Local16 Unified.Local16.Bias
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℝ}
  {T : ℝ≥0} {θ : Ω → WithTop ℝ≥0} {G K l : ℝ}

def early (θ : Ω → WithTop ℝ≥0) (T : ℝ≥0) := {ω | θ ω < (T : WithTop ℝ≥0)}

/-- Uniform over all events, hence also on the terminal sigma field. -/
theorem stop_tv (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1)
    (hs : IsStoppingTime F θ) (ht : ∀ ω, θ ω ≤ (T : WithTop ℝ≥0))
    {A : Set Ω} (ha : MeasurableSet A) :
    let Q := law P Z T
    let S := stopLaw P Z θ
    |S.real A - Q.real A| ≤ Q.real (early θ T) := by
  intro Q S
  letI : IsProbabilityMeasure Q := probability hm hn h0 T
  letI : IsProbabilityMeasure S := stop_probability hm hn hc h0 hs ht
  let B := early θ T
  have hb : MeasurableSet[hs.measurableSpace] B := hs.measurableSet_lt' T
  have he : Q.real B = S.real B := congrArg ENNReal.toReal (stop_agree hm hn hc hs ht hb)
  have hd : Q.real (A \ B) = S.real (A \ B) := by
    have hm' := ha.diff (hs.measurableSpace_le _ hb)
    unfold Q S Measure.real law stopLaw
    rw [withDensity_apply _ hm',withDensity_apply _ hm']
    apply congrArg ENNReal.toReal
    refine setLIntegral_congr_fun hm' fun ω hω => ?_
    have ht' : θ ω = (T : WithTop ℝ≥0) := (ht ω).antisymm (le_of_not_gt hω.2)
    simp only [stoppedValue,ht']
    rfl
  have hq : Q.real A ≤ Q.real B + Q.real (A \ B) :=
    (measureReal_mono (show A ⊆ B ∪ (A \ B) by
      intro ω hω
      by_cases h : ω ∈ B
      · exact Or.inl h
      · exact Or.inr ⟨hω,h⟩)).trans
      (measureReal_union_le _ _)
  have hs' : S.real A ≤ S.real B + S.real (A \ B) :=
    (measureReal_mono (show A ⊆ B ∪ (A \ B) by
      intro ω hω
      by_cases h : ω ∈ B
      · exact Or.inl h
      · exact Or.inr ⟨hω,h⟩)).trans
      (measureReal_union_le _ _)
  have hq' : Q.real (A \ B) ≤ Q.real A := measureReal_mono sdiff_subset
  have hs'' : S.real (A \ B) ≤ S.real A := measureReal_mono sdiff_subset
  change |S.real A - Q.real A| ≤ Q.real B
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable [F.IsComplete P]

theorem stopped_log_tail (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1)
    (hs : IsStoppingTime F θ) (ht : ∀ ω, θ ω ≤ (T : WithTop ℝ≥0))
    (hl : 0 < l) (hlK : l+1 ≤ K)
    (hG : (∫ ω, min K (log (Z T ω)) ∂law P Z T) < G) :
    let Q := law P Z T
    Q.real {ω | l ≤ log (stoppedValue Z θ ω)} ≤ (G + 1 / exp 1) / l := by
  intro Q
  letI : IsProbabilityMeasure Q := probability hm hn h0 T
  let A := {ω | l ≤ log (stoppedValue Z θ ω)}
  have hA : MeasurableSet A := measurableSet_le measurable_const
    ((stop_meas hm hc hs ht).mono hs.measurableSpace_le le_rfl).log
  have hi := trunc_int hm hn hc h0 hs ht hl.le
  have hj := stopped_negative hm hn hc hs ht
  have hb (x : ℝ) : 0 ≤ min l (log x) + negLog x := by
    unfold negLog
    rcases le_total l (log x) with h|h
    · rw [min_eq_left h]
      exact add_nonneg hl.le (le_max_right ..)
    · rw [min_eq_right h]
      linarith [le_max_left (-log x) (0:ℝ)]
  have h := integral_mono_ae ((integrable_const l).indicator hA) (hi.add hj.1)
    (ae_of_all _ fun ω => by
      by_cases h : ω ∈ A
      · rw [indicator_of_mem h,Pi.add_apply,min_eq_left (show l ≤ log (stoppedValue Z θ ω) from h)]
        exact le_add_of_nonneg_right (le_max_right ..)
      · rw [indicator_of_notMem h]
        exact hb _)
  rw [integral_indicator hA,setIntegral_const,smul_eq_mul,integral_add' hi hj.1] at h
  exact (le_div_iff₀ hl).mpr (h.trans
    (add_le_add ((trunc_at_stop hm hn hc h0 hs ht hl.le hlK).trans hG.le) hj.2))

def peakEvent (Z : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (l : ℝ) :=
  {ω | ∃ t ≤ T, exp l < Z t ω}

theorem threshold_risk [F.IsRightContinuous] (hm : Martingale Z F P)
    (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1)
    (hl : 0 < l) (hlK : l+1 ≤ K)
    (hG : (∫ ω, min K (log (Z T ω)) ∂law P Z T) < G) :
    let Q := law P Z T
    let θ := threshold Z T l
    IsStoppingTime F θ ∧
      Q.real (early θ T ∪ peakEvent Z T l) ≤ (G + 1 / exp 1) / l := by
  intro Q θ
  letI : IsProbabilityMeasure Q := probability hm hn h0 T
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hs : IsStoppingTime F θ := first_stop (a := 0) (fun t _ => (hm.1 t).measurable)
    (hc.mono fun _ hw => hw.isRightContinuous) T (exp l)
  refine ⟨hs, le_trans ?_ (stopped_log_tail hm hn hc h0 hs (threshold_le Z T l) hl hlK hG)⟩
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hc.filter_mono hac.ae_le] with ω hw hω
  let t := crossAt Z 0 T (exp l) ω
  have ht : exp l ≤ Z t ω := by
    rcases lt_or_ge t T with h|h
    · exact first_val hw.isRightContinuous h
    rcases hω with h'|⟨s,hs,h'⟩
    · exact (h.not_gt (WithTop.coe_lt_coe.mp h')).elim
    · have hts : t ≤ s := Function.hittingBtwn_le_of_mem
        (f := fun u => Z u ω) (A := Ioi (exp l)) (t₁ := T) bot_le h'
      rw [hts.antisymm (hs.trans h)]
      exact h'.le
  change l ≤ log (Z t ω)
  exact (Real.le_log_iff_exp_le ((exp_pos l).trans_le ht)).mpr ht

#print axioms stop_tv
#print axioms stopped_log_tail
#print axioms threshold_risk
end DotBias6
