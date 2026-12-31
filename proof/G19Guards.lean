import G19Evolve
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {a : Stable.Index} {r s : Scalar Ω} {P : Measure Ω} [IsProbabilityMeasure P]

open Unified.Shift
variable {D B : MarkedPRM a P F} {E : Set (Ω × Point)}

open Classical
variable {ι : Type*} [Fintype ι] {M : Ω → Measure Point}

variable {V : ι → Window a} {C : Window a}
def wcut (V : Window a) (U : Set Point) (h : MeasurableSet U) : Window a :=
  ⟨V.carrier ∩ U,V.measurable.inter h,ne_top_of_le_ne_top V.finite (measure_mono inter_subset_left)⟩

structure Guards (r s : Scalar Ω) (C : Window a) (V : ι → Window a) : Prop where
  disjoint : Pairwise fun i j => Disjoint (V i).carrier (V j).carrier
  inside : ∀ i, (V i).carrier ⊆ C.carrier
  first : ∀ w i q, scaleMark r w q ∈ (V i).carrier → scaleMark r w q ∈ live → q ∈ C.carrier
  second : ∀ w i q, scaleMark s w q ∈ (V i).carrier → scaleMark s w q ∈ live → q ∈ C.carrier

theorem Guards.cut (g : Guards r s C V) {H : Set ℝ≥0} (h : MeasurableSet H) :
    Guards r s (wcut C _ (measurable_fst h)) (fun i => wcut (V i) _ (measurable_fst h)) where
  disjoint _ _ he := (g.disjoint he).mono inter_subset_left inter_subset_left
  inside i := inter_subset_inter_left _ (g.inside i)
  first w i q hm hl := ⟨g.first w i q hm.1 hl,hm.2⟩
  second w i q hm hl := ⟨g.second w i q hm.1 hl,hm.2⟩

theorem grow_inside (n : ℕ) {r : Scalar Ω} (hr : ∀ t w x, r t w x ∈ Icc 0 1)
    (w : Ω) (q : Point) (hm : scaleMark r w q ∈ (grow a n).carrier)
    (hl : scaleMark r w q ∈ live) : q ∈ (grow a n).carrier := by
  obtain ⟨t,x,z⟩ := q
  obtain ⟨mt,mx,mm⟩ := hm
  refine ⟨mt,mx,?_⟩
  rcases le_or_gt z 0 with h|h
  · exact Or.inl h
  rcases mm with he|he
  · exact False.elim (hl (le_antisymm he (mul_nonneg (hr t w x).1 h.le)))
  exact Or.inr ((show floorMark n < r t w x * z from he).trans_le
    (mul_le_of_le_one_left h.le (hr t w x).2))

theorem grow_guards (un : UnitWeights F a.val r s) (n : ℕ)
    (hd : Pairwise fun i j => Disjoint (V i).carrier (V j).carrier) :
    Guards r s (grow a n) (fun i => wcut (V i) _ (grow a n).measurable) where
  disjoint _ _ he := (hd he).mono inter_subset_left inter_subset_left
  inside _ := inter_subset_right
  first w _ q hm := grow_inside n (fun t w x => (unit_le un t w x).1) w q hm.2
  second w _ q hm := grow_inside n (fun t w x => (unit_le un t w x).2) w q hm.2

theorem Guards.rate (g : Guards r s C V) :
    ∑ i, (intensity a).real (V i).carrier ≤ (intensity a).real C.carrier := by
  rw [← measureReal_iUnion_fintype (f:=fun i => (V i).carrier) g.disjoint
    (fun i => (V i).measurable) (fun i => (V i).finite)]
  exact measureReal_mono (iUnion_subset g.inside) C.finite

theorem Guards.dom (g : Guards r s C V) (un : UnitWeights F a.val r s) (D B : MarkedPRM a P F)
    (w : Ω) : scaledSum D B r s w (⋃ i, (V i).carrier) ≤ D.N w C.carrier + B.N w C.carrier := by
  have hu := MeasurableSet.iUnion (fun i => (V i).measurable)
  rw [scaledSum,coalesced,Measure.restrict_apply hu,Measure.add_apply,
    Measure.map_apply (scale_meas un.1 w) (hu.inter live_meas),
    Measure.map_apply (scale_meas un.2.1 w) (hu.inter live_meas)]
  refine add_le_add (measure_mono ?_) (measure_mono ?_)
  · intro q h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h.1
    exact g.first w i q hi h.2
  intro q h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h.1
  exact g.second w i q hi h.2

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.wcut
#print axioms SHEUnified.Group19.Triangle.wcut
#check @SHEUnified.Group19.Triangle.Guards
#print axioms SHEUnified.Group19.Triangle.Guards
#check @SHEUnified.Group19.Triangle.Guards.cut
#print axioms SHEUnified.Group19.Triangle.Guards.cut
#check @SHEUnified.Group19.Triangle.grow_inside
#print axioms SHEUnified.Group19.Triangle.grow_inside
#check @SHEUnified.Group19.Triangle.grow_guards
#print axioms SHEUnified.Group19.Triangle.grow_guards
#check @SHEUnified.Group19.Triangle.Guards.rate
#print axioms SHEUnified.Group19.Triangle.Guards.rate
#check @SHEUnified.Group19.Triangle.Guards.dom
#print axioms SHEUnified.Group19.Triangle.Guards.dom

