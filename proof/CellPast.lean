import CMCanon
import CMCell
import CellStable

/-! Taking bounded nonnegative representatives in a completed driving
history. Only the representative is used on a translated record. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open Unified.Stable SHEClosed.Actual.Tight
namespace DotCM.Cells

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {α : Index}

theorem past_factor [P.IsComplete] {E : Type*} [n : MeasurableSpace E]
    {X : Ω → E} (hx : Measurable X) {D : Ω → ℝ}
    (hd : Measurable[aug P (MeasurableSpace.comap X n)] D)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ᵐ ω ∂P, D ω ∈ Icc 0 C) :
    ∃ f : E → ℝ, Measurable f ∧ (∀ x, f x ∈ Icc 0 C) ∧ D =ᵐ[P] f ∘ X := by
  let J := MeasurableSpace.comap X n
  let : MeasurableSpace Ω := m
  have hj : J ≤ m := hx.comap_le
  have ha : aug P J ≤ m := aug_le hj
  have hi : Integrable D P := Integrable.of_bound (hd.mono ha le_rfl).aestronglyMeasurable C
    (hb.mono fun ω h => by rw [Real.norm_eq_abs,abs_of_nonneg h.1]; exact h.2)
  have hm : Measurable[J] (P[D | J]) := stronglyMeasurable_condExp.measurable
  have he : P[D | J] =ᵐ[P] P[D | aug P J] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq ha hi
      (fun _ _ _ => integrable_condExp.integrableOn) ?_
      (hm.mono (le_aug P J) le_rfl).aestronglyMeasurable
    rintro S ⟨A,hA,e⟩ _
    rw [setIntegral_congr_set e,setIntegral_congr_set (f:=D) e,setIntegral_condExp hj hi hA]
  rw [condExp_of_stronglyMeasurable ha hd.stronglyMeasurable hi] at he
  obtain ⟨g,hg,eg⟩ := hm.exists_eq_measurable_comp
  rw [eg] at he
  refine ⟨fun x => max 0 (min C (g x)),measurable_const.max (measurable_const.min hg),
    fun x => ⟨le_max_left ..,max_le hc (min_le_left ..)⟩,?_⟩
  filter_upwards [he,hb] with ω e h
  simp only [Function.comp_apply] at e ⊢
  rw [e,min_eq_right h.2,max_eq_right h.1]

def oldMarks (a : ℝ≥0) (ν : Measure Point) := ν.restrict {p : Point | p.1 ≤ a}

theorem measurable_oldMarks (a : ℝ≥0) : Measurable (oldMarks a) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  simp only [oldMarks,Measure.restrict_apply hB]
  exact Measure.measurable_coe (hB.inter (measurableSet_le measurable_fst measurable_const))

theorem oldMarks_insert (a : ℝ≥0) (ν : Measure Point) (p : Point) (h : a < p.1) :
    oldMarks a (ν + Measure.dirac p) = oldMarks a ν := by
  ext B hB
  have hs : MeasurableSet {q : Point | q.1 ≤ a} := measurableSet_le measurable_fst measurable_const
  rw [oldMarks,oldMarks,Measure.restrict_apply hB,Measure.restrict_apply hB,
    Measure.add_apply,Measure.dirac_apply' _ (hB.inter hs),indicator_of_notMem,add_zero]
  exact fun he => h.not_ge he.2

theorem oldWhite_shift {a : ℝ≥0} {B : NoiseSet}
    (ht : ∀ p ∈ B.carrier, (a:ℝ) < p.1) (w : NoiseRecord) (h : ℝ) :
    leftRecord a (translate (h • unitCell B) w) = leftRecord a w := by
  funext A
  have he : (leftSet A a).carrier ∩ B.carrier = ∅ := by
    exact eq_empty_of_forall_notMem fun p e => (ht p e.2).not_ge e.1.2
  simp only [leftRecord,translate,real_inner_smul_right,cell_overlap,he,
    measureReal_empty,zero_div,mul_zero,add_zero]

end DotCM.Cells
#print axioms DotCM.Cells.past_factor
#print axioms DotCM.Cells.oldMarks_insert
#print axioms DotCM.Cells.oldWhite_shift
