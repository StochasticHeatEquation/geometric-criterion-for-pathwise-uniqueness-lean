import Unified.Local17.LateBoundary
import Mathlib.Data.Set.Card

open Unified
open MeasureTheory Set Filter SheTheorem ProbabilityTheory
open scoped ENNReal NNReal Topology ENat
noncomputable section
namespace Unified.Local17.Physical


/- The canonical profile is kept even off the regular set. Reassembling it
   makes the single-window zoom identity applicable on the whole state space. -/
theorem profile_reassembly (μ : FM) :
    Shift.recoveredProfile (Shift.assemble (Shift.recoveredProfile μ)) =
      Shift.recoveredProfile μ := by
  classical
  have ht : Paths.densityMeasure (Shift.recoveredProfile μ) univ < ∞ := by
    rw [Shift.recoveredProfile, Function.extend_def]
    split
    next h => exact (Classical.choose h).property
    · simp [Paths.densityMeasure]
  have he : (Shift.assemble (Shift.recoveredProfile μ) : Measure ℝ) =
      Paths.densityMeasure (Shift.recoveredProfile μ) := by
    unfold Shift.assemble
    erw [dite_eq_left ht]
    rfl
  exact ContinuousMap.coe_injective (Paths.density_unique (Shift.recoveredProfile _).continuous
    (Shift.recoveredProfile μ).continuous
    ((Shift.recover_spec (Shift.assemble_regular _)).symm.trans he))

theorem boundary_window_borel {a b : ℝ} (hab : a < b) :
    MeasurableSet {μ : FM | (lateBoundary μ ∩ Ioo a b).Nonempty} := by
  let r := (b-a)/2
  let x := (a+b)/2
  have hr : 0 < r := by unfold r; linarith
  let Y := Shift.assemble ∘ Shift.recoveredProfile
  have hy : Measurable Y := Shift.measurable_assemble.comp Shift.measurable_recover
  have e : {μ : FM | (lateBoundary μ ∩ Ioo a b).Nonempty} =
      Y ⁻¹' (focus (r^2) 0 x ⁻¹' unitBoundary) := by
    ext μ
    have he : lateBoundary (Y μ) = lateBoundary μ := by
      unfold lateBoundary Resolve.value
      simp only [Y,Function.comp_apply,profile_reassembly]
    change (lateBoundary μ ∩ Ioo a b).Nonempty ↔ focus (r^2) 0 x (Y μ) ∈ unitBoundary
    rw [unitBoundary_iff (sq_pos_of_pos hr) 0 x (show Y μ ∈ Shift.regularMeasures from
      Shift.assemble_regular _), he,Real.sqrt_sq hr.le,
      show x-r = a by unfold x r; ring,show x+r = b by unfold x r; ring]
  rw [e]
  exact hy (focus_meas _ _ _ unitBoundary_meas)

def rationalWindow (q : ℚ × ℚ) : Set ℝ := Ioo (q.1 : ℝ) (q.2 : ℝ)

theorem rational_inner {x : ℝ} {U : Set ℝ} (hu : IsOpen U) (hx : x ∈ U) :
    ∃ q : ℚ × ℚ, x ∈ rationalWindow q ∧ rationalWindow q ⊆ U := by
  obtain ⟨a,b,⟨ha,hb⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hu.mem_nhds hx)
  obtain ⟨c,hac,hcx⟩ := exists_rat_btwn ha
  obtain ⟨d,hxd,hdb⟩ := exists_rat_btwn hb
  exact ⟨(c,d),⟨hcx,hxd⟩,fun _ h => hs ⟨hac.trans h.1,h.2.trans hdb⟩⟩

/-- A countable family of tests, including the empty family at m = 0. -/
def validWindows {m : ℕ} (W : Set ℝ) (q : Fin m → ℚ × ℚ) : Prop :=
  (∀ i, ((q i).1 : ℝ) < ((q i).2 : ℝ) ∧ rationalWindow (q i) ⊆ W) ∧
  Pairwise fun i j => Disjoint (rationalWindow (q i)) (rationalWindow (q j))

theorem encard_rational_iff (S : Set ℝ) {W : Set ℝ} (hw : IsOpen W) (m : ℕ) :
    (m : ℕ∞) ≤ (S ∩ W).encard ↔
      ∃ q : Fin m → ℚ × ℚ, validWindows W q ∧
        ∀ i, (S ∩ rationalWindow (q i)).Nonempty := by
  rw [Set.le_encard_iff_exists_fin_injective]
  constructor
  · rintro ⟨f,hf,inj⟩
    obtain ⟨U,hu,sep⟩ := (finite_range f).t2_separation
    choose q hq hs using fun i => rational_inner ((hu (f i)).2.inter hw)
      (show f i ∈ U (f i) ∩ W from ⟨(hu (f i)).1,(hf i).2⟩)
    refine ⟨q,⟨fun i => ⟨(hq i).1.trans (hq i).2,(hs i).trans inter_subset_right⟩,?_⟩,
      fun i => ⟨f i,(hf i).1,hq i⟩⟩
    intro i j hij
    have d : Disjoint (U (f i)) (U (f j)) :=
      sep (mem_range_self i) (mem_range_self j) (inj.ne hij)
    exact d.mono ((hs i).trans inter_subset_left) ((hs j).trans inter_subset_left)
  · rintro ⟨q,⟨hs,hd⟩,hit⟩
    choose f hf using hit
    refine ⟨f,fun i => ⟨(hf i).1,(hs i).2 (hf i).2⟩,?_⟩
    intro i j he
    by_contra hij
    exact disjoint_left.mp (hd hij) (hf i).2 (he.symm ▸ (hf j).2 : f i ∈ rationalWindow (q j))

theorem many_boundary_borel (m : ℕ) {W : Set ℝ} (hw : IsOpen W) :
    MeasurableSet {μ : FM | (m : ℕ∞) ≤ (lateBoundary μ ∩ W).encard} := by
  let Q := {q : Fin m → ℚ × ℚ // validWindows W q}
  have e : {μ : FM | (m : ℕ∞) ≤ (lateBoundary μ ∩ W).encard} =
      ⋃ q : Q, ⋂ i, {μ : FM | (lateBoundary μ ∩ rationalWindow (q.val i)).Nonempty} := by
    ext μ
    simp only [mem_ofPred_eq,mem_iUnion,mem_iInter,encard_rational_iff _ hw]
    exact ⟨fun ⟨q,hq,h⟩ => ⟨⟨q,hq⟩,h⟩,fun ⟨q,h⟩ => ⟨q.val,q.property,h⟩⟩
  rw [e]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iInter fun i =>
    boundary_window_borel (q.property.1 i).1

theorem many_boundary_density {μ : FM} {v : ℝ → ℝ≥0} (hv : Continuous v)
    (he : (μ : Measure ℝ) = Paths.densityMeasure v) (W : Set ℝ) (m : ℕ) :
    (m : ℕ∞) ≤ (lateBoundary μ ∩ W).encard ↔
      ∃ f : Fin m → ℝ, (∀ i, f i ∈ frontier {x | v x = 0} ∩ W) ∧ Function.Injective f := by
  rw [lateBoundary_eq hv he,Set.le_encard_iff_exists_fin_injective]

theorem many_unit_borel (m : ℕ) :
    MeasurableSet {μ : FM | (m : ℕ∞) ≤ (lateBoundary μ ∩ Ioo (-1) 1).encard} :=
  many_boundary_borel m isOpen_Ioo

theorem many_two_borel (j : ℕ) :
    MeasurableSet {μ : FM | ((j+1 : ℕ) : ℕ∞) ≤ (lateBoundary μ ∩ Ioo (-2) 2).encard} :=
  many_boundary_borel (j+1) isOpen_Ioo

theorem many_preimage {Ω : Type*} (X : Paths.Process Ω) (j : ℕ) :
    {ω | ((j+1 : ℕ) : ℕ∞) ≤ (terminalBoundary X ω ∩ Ioo (-2) 2).encard} =
      X 1 ⁻¹' {μ : FM | ((j+1 : ℕ) : ℕ∞) ≤ (lateBoundary μ ∩ Ioo (-2) 2).encard} := rfl

theorem many_probability_borel (K : Law) (m : ℕ) :
    Measurable (fun μ => (K 1 μ).real
      {ν : FM | (m : ℕ∞) ≤ (lateBoundary ν ∩ Ioo (-1) 1).encard}) :=
  ((K 1).measurable_coe (many_unit_borel m)).ennreal_toReal

end Unified.Local17.Physical

#check Unified.Local17.Physical.profile_reassembly
#print axioms Unified.Local17.Physical.profile_reassembly
#check Unified.Local17.Physical.boundary_window_borel
#print axioms Unified.Local17.Physical.boundary_window_borel
#check Unified.Local17.Physical.rationalWindow
#print axioms Unified.Local17.Physical.rationalWindow
#check Unified.Local17.Physical.rational_inner
#print axioms Unified.Local17.Physical.rational_inner
#check Unified.Local17.Physical.validWindows
#print axioms Unified.Local17.Physical.validWindows
#check Unified.Local17.Physical.encard_rational_iff
#print axioms Unified.Local17.Physical.encard_rational_iff
#check Unified.Local17.Physical.many_boundary_borel
#print axioms Unified.Local17.Physical.many_boundary_borel
#check Unified.Local17.Physical.many_boundary_density
#print axioms Unified.Local17.Physical.many_boundary_density
#check Unified.Local17.Physical.many_unit_borel
#print axioms Unified.Local17.Physical.many_unit_borel
#check Unified.Local17.Physical.many_two_borel
#print axioms Unified.Local17.Physical.many_two_borel
#check Unified.Local17.Physical.many_preimage
#print axioms Unified.Local17.Physical.many_preimage
#check Unified.Local17.Physical.many_probability_borel
#print axioms Unified.Local17.Physical.many_probability_borel
