import Unified.MildShiftPRM
import Mathlib.MeasureTheory.Constructions.Projective

/-! The count profile of a marked PRM has a unique law, including on
overlapping windows. Disjointization here uses the finitely many membership patterns. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {F G : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index}
    (D : MarkedPRM a P F) (E : MarkedPRM a P G)
    {ι : Type*}

open Classical
section
variable [Fintype ι] (A : ι → Window a)

theorem disjointCounts (hd : Pairwise (fun i j => Disjoint (A i).carrier (A j).carrier)) :
    iIndepFun (fun i => D.count (A i)) P := by
  let e := Fintype.equivFin ι
  have h := D.disjoint _ (fun j => A (e.symm j)) (fun _ _ hn => hd (e.symm.injective.ne hn))
  simpa using h.precomp e.injective

def atom (b : ι → Prop) : Window a where
  carrier := (⋃ i, (A i).carrier) ∩ ⋂ i, {p | p ∈ (A i).carrier ↔ b i}
  measurable := by
    refine (MeasurableSet.iUnion fun i => (A i).measurable).inter
      (MeasurableSet.iInter fun i => ?_)
    by_cases h : b i
    · simpa only [h,iff_true,ofPred_mem_eq] using (A i).measurable
    simp only [h,iff_false]
    exact (A i).measurable.compl
  finite := by
    refine ne_top_of_le_ne_top ?_ ((measure_mono inter_subset_left).trans (measure_iUnion_le _))
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun i _ => (A i).finite

theorem atom_disjoint :
    Pairwise (fun b c => Disjoint (atom A b).carrier (atom A c).carrier) := by
  intro b c hbc
  apply disjoint_left.mpr
  intro p hb hc
  exact hbc (funext fun i => propext
    ((show p ∈ (A i).carrier ↔ b i from mem_iInter.mp hb.2 i).symm.trans (mem_iInter.mp hc.2 i)))

def recover (v : (ι → Prop) → ℕ) (i : ι) : ℕ :=
  ⌊(∑' b : {b : ι → Prop // b i}, (v b.val : ℝ≥0∞)).toReal⌋₊

theorem recover_count : (fun ω i => D.count (A i) ω) =ᵐ[P]
    recover ∘ (fun ω b => D.count (atom A b) ω) := by
  filter_upwards [ae_all_iff.mpr fun i => D.version (A i),
    ae_all_iff.mpr fun b => D.version (atom A b)] with ω he ha
  funext i
  have hu : (A i).carrier = ⋃ b : {b : ι → Prop // b i}, (atom A b.val).carrier := by
    ext p
    constructor
    · intro hp
      exact mem_iUnion.mpr ⟨⟨(fun j => p ∈ (A j).carrier),hp⟩,
        mem_iUnion.mpr ⟨i,hp⟩,mem_iInter.mpr fun _ => Iff.rfl⟩
    · intro hp
      obtain ⟨b,hb⟩ := mem_iUnion.mp hp
      exact (show p ∈ (A i).carrier ↔ b.val i from mem_iInter.mp hb.2 i).mpr b.property
  have hh := he i
  rw [hu,measure_iUnion (fun _ _ h => atom_disjoint A (Subtype.val_injective.ne h))
    (fun b => (atom A b.val).measurable)] at hh
  simp only [ha] at hh
  simp only [Function.comp_apply,recover,hh,ENNReal.toReal_natCast,Nat.floor_natCast]

theorem count_joint_finite : P.map (fun ω i => D.count (A i) ω) =
    P.map (fun ω i => E.count (A i) ω) := by
  rw [Measure.map_congr (recover_count D A),Measure.map_congr (recover_count E A),
    ← Measure.map_map (show Measurable (recover (ι:=ι)) from .of_discrete)
      (measurable_pi_iff.mpr fun _ => D.measurable _),
    ← Measure.map_map (show Measurable (recover (ι:=ι)) from .of_discrete)
      (measurable_pi_iff.mpr fun _ => E.measurable _),
    (disjointCounts D _ (atom_disjoint A)).map_fun_eq_pi_map
      (fun _ => (D.measurable _).aemeasurable),
    (disjointCounts E _ (atom_disjoint A)).map_fun_eq_pi_map
      (fun _ => (E.measurable _).aemeasurable)]
  simp only [D.law,E.law]

end

def profile (count : Window a → Ω → ℕ) (A : ι → Window a) (ω : Ω) (i : ι) :=
  count (A i) ω

theorem count_joint (A : ι → Window a) : P.map (profile D.count A) = P.map (profile E.count A) := by
  apply IsProjectiveLimit.unique (P := fun J : Finset ι =>
    P.map (fun ω (j : J) => D.count (A j.val) ω))
  · intro J
    rw [Measure.map_map (Finset.measurable_restrict J)
      (show Measurable (profile D.count A) from measurable_pi_iff.mpr fun _ => D.measurable _)]
    rfl
  · intro J
    rw [Measure.map_map (Finset.measurable_restrict J)
      (show Measurable (profile E.count A) from measurable_pi_iff.mpr fun _ => E.measurable _)]
    exact count_joint_finite E D (fun j : J => A j.val)

abbrev after (a : Index) (s : ℝ≥0) := {B : Window a // ∀ p ∈ B.carrier, s < p.1}

omit m in
theorem future_profile (count : Window a → Ω → ℕ) (s : ℝ≥0) :
    futureCounts count s = MeasurableSpace.comap (profile count
      (fun i : after a s => i.val)) inferInstance := by
  unfold futureCounts MeasurableSpace.pi
  rw [MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp]
  rfl

end Unified.Shift
#print axioms Unified.Shift.count_joint
#print axioms Unified.Shift.future_profile
