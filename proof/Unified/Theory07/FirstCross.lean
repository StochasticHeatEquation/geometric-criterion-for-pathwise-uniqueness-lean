import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Moments.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology Function
noncomputable section
namespace Unified.Theory07.Killing
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {T t : ℝ≥0} {a : ℝ}

theorem normal_tail {X : Ω → ℝ} (h : HasLaw X (gaussianReal 0 T) P)
    (hT : 0 < T) (ha : 0 ≤ a) :
    P.real {ω | a ≤ X ω} ≤ exp (-(a^2)/(2*T)) := by
  have ht : (0:ℝ) < T := by exact_mod_cast hT
  have hi : Integrable (fun ω => exp (a/T*X ω)) P :=
    h.integrable_comp (integrable_exp_mul_gaussianReal _)
  have hu := measure_ge_le_exp_mul_mgf a (div_nonneg ha ht.le) hi
  rw [mgf_gaussianReal h,← exp_add] at hu
  refine hu.trans_eq (congrArg exp ?_)
  field_simp
  ring

theorem normal_half {X : Ω → ℝ} (h : HasLaw X (gaussianReal 0 T) P) :
    1/2 ≤ P.real {ω | 0 ≤ X ω} := by
  have hn : HasLaw (-X) (gaussianReal 0 T) P := by simpa using gaussianReal_neg h
  have eq : P.real {ω | 0 ≤ -X ω} = P.real {ω | 0 ≤ X ω} :=
    (hn.measureReal_eq (p := fun x => 0 ≤ x) measurableSet_Ici).trans
      (h.measureReal_eq (p := fun x => 0 ≤ x) measurableSet_Ici).symm
  have hs : univ ⊆ {ω | 0 ≤ X ω} ∪ {ω | 0 ≤ -X ω} := by
    intro ω _
    exact (le_total 0 (X ω)).imp_right neg_nonneg.mpr
  have hle := (measureReal_mono (μ := P) hs).trans (measureReal_union_le _ _)
  rw [probReal_univ,eq] at hle
  linarith

def crossing (W : ℝ≥0 → Ω → ℝ) (a : ℝ) (t : ℝ≥0) := {ω | a < W t ω}

def first (W : ℝ≥0 → Ω → ℝ) (a : ℝ) (s : Finset ℝ≥0) (t : ℝ≥0) :=
  crossing W a t \ ⋃ v ∈ s.filter (· < t), crossing W a v

def late (W : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) := {ω | 0 ≤ W T ω - W t ω}

omit [IsProbabilityMeasure P] in
theorem first_nullMeas (h : IsPreBrownianReal W P) (s : Finset ℝ≥0) (t : ℝ≥0) (a : ℝ) :
    NullMeasurableSet (first W a s t) P := by
  have hm (v : ℝ≥0) : NullMeasurableSet (crossing W a v) P :=
    nullMeasurableSet_lt aemeasurable_const (h.aemeasurable v)
  exact (hm t).diff (NullMeasurableSet.biUnion (Finset.countable_toSet _) (fun v _ => hm v))

omit [IsProbabilityMeasure P] in
theorem first_indep (h : IsPreBrownianReal W P) (ht : t ≤ T)
    (s : Finset ℝ≥0) (a : ℝ) :
    P.real (late W T t ∩ first W a s t) = P.real (late W T t) * P.real (first W a s t) := by
  let A : Set (ℝ≥0 → ℝ) := {f | 0 ≤ f (T-t)}
  let B : Set (Iic t → ℝ) :=
    {f | a < f ⟨t,mem_Iic.mpr le_rfl⟩} \ ⋃ v ∈ s.filter (· < t), {f | a < f ⟨min v t,min_le_right v t⟩}
  have ha : MeasurableSet A := measurableSet_le measurable_const (measurable_pi_apply _)
  have hb : MeasurableSet B := by
    exact (measurableSet_lt measurable_const (measurable_pi_apply _)).diff
      (MeasurableSet.biUnion (Finset.countable_toSet _) (fun v _ =>
        measurableSet_lt measurable_const (measurable_pi_apply _)))
  have ea : (fun ω v => W (t+v) ω - W t ω) ⁻¹' A = late W T t := by
    ext ω
    simp [A,late,add_tsub_cancel_of_le ht]
  have eb : (fun ω (v : Iic t) => W v ω) ⁻¹' B = first W a s t := by
    unfold B first
    rw [preimage_sdiff,preimage_iUnion₂]
    congr 1
    apply iUnion₂_congr
    intro v hv
    ext ω
    change a < W (min v t) ω ↔ a < W v ω
    rw [min_eq_left (Finset.mem_filter.mp hv).2.le]
  have e := (h.indepFun_shift t).measure_inter_preimage_eq_mul A B ha hb
  rw [ea,eb] at e
  simp only [measureReal_def,e,ENNReal.toReal_mul]

theorem first_bound (h : IsPreBrownianReal W P) (ht : t ≤ T) (s : Finset ℝ≥0) (a : ℝ) :
    P.real (first W a s t) ≤ 2*P.real (late W T t ∩ first W a s t) := by
  rw [first_indep h ht]
  have hp : 1/2 ≤ P.real (late W T t) := normal_half (h.hasLaw_sub T t)
  nlinarith only [mul_le_mul_of_nonneg_right hp (measureReal_nonneg (μ := P) (s := first W a s t))]

theorem finite_max (h : IsPreBrownianReal W P) (hT : 0 < T) (ha : 0 ≤ a)
    (s : Finset ℝ≥0) (hs : ∀ t ∈ s, t ≤ T) :
    P.real (⋃ t ∈ s, crossing W a t) ≤ 2*exp (-(a^2)/(2*T)) := by
  classical
  let A := first W a s
  let B (t : ℝ≥0) := late W T t ∩ A t
  have hc : (⋃ t ∈ s, crossing W a t) ⊆ ⋃ t ∈ s, A t := by
    intro ω hω
    obtain ⟨t,ht,hw⟩ := mem_iUnion₂.mp hω
    let f := s.filter (fun v => ω ∈ crossing W a v)
    have hf : f.Nonempty := ⟨t,Finset.mem_filter.mpr ⟨ht,hw⟩⟩
    have ht' := Finset.mem_filter.mp (f.min'_mem hf)
    refine mem_iUnion₂.mpr ⟨_,ht'.1,ht'.2,?_⟩
    intro hz
    obtain ⟨v,hv,hw'⟩ := mem_iUnion₂.mp hz
    obtain ⟨hv',hl⟩ := Finset.mem_filter.mp hv
    exact (not_lt_of_ge (f.min'_le v (Finset.mem_filter.mpr ⟨hv',hw'⟩))) hl
  have hd : PairwiseDisjoint (↑s) B := by
    intro t ht v hv hne
    apply disjoint_left.mpr
    intro ω hx hy
    rcases lt_or_gt_of_ne hne with he|he
    · exact hy.2.2 (mem_iUnion₂.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,he⟩,hx.2.1⟩)
    · exact hx.2.2 (mem_iUnion₂.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,he⟩,hy.2.1⟩)
  have hm (t : ℝ≥0) (_ : t ∈ s) : NullMeasurableSet (B t) P :=
    (nullMeasurableSet_le aemeasurable_const ((h.aemeasurable T).sub (h.aemeasurable t))).inter
      (first_nullMeas h s t a)
  have he : (⋃ t ∈ s, B t) ⊆ {ω | a ≤ W T ω} := by
    intro ω hω
    obtain ⟨t,_,hl,hf⟩ := mem_iUnion₂.mp hω
    exact le_trans (le_of_lt (show a < W t ω from hf.1)) (sub_nonneg.mp hl)
  calc
    _ ≤ ∑ t ∈ s, P.real (A t) := (measureReal_mono hc (measure_ne_top P _)).trans (measureReal_biUnion_finset_le s A)
    _ ≤ ∑ t ∈ s, 2 * P.real (B t) :=
      Finset.sum_le_sum fun t ht => first_bound h (hs t ht) s a
    _ = 2 * P.real (⋃ t ∈ s, B t) := by
      rw [measureReal_biUnion_finset₀ hd.aedisjoint hm,Finset.mul_sum]
    _ ≤ 2 * exp (-(a^2)/(2*T)) := mul_le_mul_of_nonneg_left
      ((measureReal_mono he).trans (normal_tail (h.hasLaw_eval T) hT ha)) (by norm_num)

#print axioms normal_tail
#print axioms normal_half
#print axioms first_nullMeas
#print axioms first_indep
#print axioms first_bound
#print axioms finite_max
end Unified.Theory07.Killing
