import Unified.Local18.BoxZoom
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Set.Card

/-! Deterministic last step of v8 zoom-boundary-hits-proof, lines 46–49 and 74–75.
The separation from all other sites needed for the heat estimate has no role here. -/

open MeasureTheory Set Unified.Shift
open scoped NNReal ENNReal ENat
noncomputable section
namespace Unified.Local18

local notation "FM" => FiniteMeasure ℝ

/-- The open-set form of BoxZoom.gap_zero, with no prescribed length or midpoint. -/
theorem empty_open_profile {η : FM} (reg : η ∈ regularMeasures) {J : Set ℝ}
    (op : IsOpen J) (gap : (η : Measure ℝ) J = 0) {y : ℝ} (hy : y ∈ J) :
    readProfile η y = 0 := by
  let v := recoveredProfile η
  have ho : IsOpen ({z : ℝ | v z ≠ 0} ∩ J) :=
    (isClosed_eq v.continuous continuous_const).isOpen_compl.inter op
  by_contra hn
  have pos := ho.measure_pos volume ⟨y,hn,hy⟩
  rw [recover_spec reg,Paths.densityMeasure,
    withDensity_apply_eq_zero v.continuous.measurable.coe_nnreal_ennreal] at gap
  apply (ne_of_gt (pos.trans_le (measure_mono ?_))) gap
  rintro z ⟨hz,hj⟩
  exact ⟨fun h => hz (ENNReal.coe_eq_zero.mp h),hj⟩

/-- Localize the crossing in the closed hull itself, including its endpoints.
Unlike the final scaled unit hit, this retains which pair supplied the point. -/
theorem pair_boundary_in_hull {η : FM} (reg : η ∈ regularMeasures)
    {x : ℝ} {J : Set ℝ} (op : IsOpen J) (nonempty : J.Nonempty)
    (pos : 0 < readProfile η x) (gap : (η : Measure ℝ) J = 0) :
    (frontier {z | readProfile η z = 0} ∩ closedConvexHull ℝ (insert x J)).Nonempty := by
  let S := {z | readProfile η z = 0}
  let H := closedConvexHull ℝ (insert x J)
  have cs : IsClosed S := isClosed_eq (recoveredProfile η).continuous continuous_const
  have conn : IsPreconnected H := convex_closedConvexHull.isPreconnected
  have inc : insert x J ⊆ H := subset_closedConvexHull
  obtain ⟨y,hy⟩ := nonempty
  have iy := inc (mem_insert_of_mem x hy)
  have ix := inc (mem_insert x J)
  have zy : y ∈ S := empty_open_profile reg op gap hy
  have nx : x ∈ Sᶜ := pos.ne'
  by_contra hn
  have inside (z) (hz : z ∈ H) (ez : z ∈ S) : z ∈ interior S := by
    by_contra h
    exact hn ⟨z,cs.frontier_eq.symm ▸ (show z ∈ S \ interior S from ⟨ez,h⟩),hz⟩
  have cover : H ⊆ interior S ∪ Sᶜ := by
    intro z hz
    by_cases h : z ∈ S
    · exact Or.inl (inside z hz h)
    exact Or.inr h
  obtain ⟨z,_,hi,hc⟩ := conn (interior S) Sᶜ isOpen_interior cs.isOpen_compl cover
    ⟨y,iy,inside y iy zy⟩ ⟨x,ix,nx⟩
  exact hc (interior_subset hi)

variable {η : FM} {m : ℕ} {x : Fin m → ℝ} {J : Fin m → Set ℝ}

/-- The selected points retain their hull labels. This includes the empty family. -/
theorem finite_pair_witnesses (reg : η ∈ regularMeasures)
    (op : ∀ i, IsOpen (J i)) (ne : ∀ i, (J i).Nonempty)
    (sep : Pairwise fun i j => Disjoint (closedConvexHull ℝ (insert (x i) (J i)))
      (closedConvexHull ℝ (insert (x j) (J j))))
    (pos : ∀ i, 0 < readProfile η (x i)) (gap : ∀ i, (η : Measure ℝ) (J i) = 0) :
    ∃ z : Fin m → ℝ, (∀ i, z i ∈ frontier {y | readProfile η y = 0} ∩
      closedConvexHull ℝ (insert (x i) (J i))) ∧ Function.Injective z := by
  choose z hz using fun i => pair_boundary_in_hull reg (op i) (ne i) (pos i) (gap i)
  refine ⟨z,hz,?_⟩
  intro i j he
  by_contra hij
  exact disjoint_left.mp (sep hij) (hz i).2 (he.symm ▸ (hz j).2)

/-- A finite collection of separated positive-site / vacant-open-set pairs
forces at least as many different points of the actual zero-set boundary.
No finiteness of the entire boundary, nor a positive lower bound on m, is needed. -/
theorem finite_pair_boundary (reg : η ∈ regularMeasures)
    (op : ∀ i, IsOpen (J i)) (ne : ∀ i, (J i).Nonempty)
    (sep : Pairwise fun i j => Disjoint (closedConvexHull ℝ (insert (x i) (J i)))
      (closedConvexHull ℝ (insert (x j) (J j))))
    (win : ∀ i, closedConvexHull ℝ (insert (x i) (J i)) ⊆ Ioo (-1:ℝ) 1)
    (pos : ∀ i, 0 < readProfile η (x i)) (gap : ∀ i, (η : Measure ℝ) (J i) = 0) :
    (m : ℕ∞) ≤ (frontier {y | readProfile η y = 0} ∩ Ioo (-1:ℝ) 1).encard := by
  obtain ⟨z,hz,inj⟩ := finite_pair_witnesses reg op ne sep pos gap
  exact (Set.le_encard_iff_exists_fin_injective _ m).mpr
    ⟨z,fun i => ⟨(hz i).1,win i (hz i).2⟩,inj⟩

/-- Check the empty family through the same implication, without choosing a point. -/
example (reg : η ∈ regularMeasures) :
    (0 : ℕ∞) ≤ (frontier {y | readProfile η y = 0} ∩ Ioo (-1:ℝ) 1).encard := by
  simpa only [Nat.cast_zero] using
    (finite_pair_boundary (m:=0) (x:=Fin.elim0) (J:=Fin.elim0) reg
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun {i _} _ => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i))

end Unified.Local18

#check Unified.Local18.empty_open_profile
#print axioms Unified.Local18.empty_open_profile
#check Unified.Local18.pair_boundary_in_hull
#print axioms Unified.Local18.pair_boundary_in_hull
#check Unified.Local18.finite_pair_witnesses
#print axioms Unified.Local18.finite_pair_witnesses
#check Unified.Local18.finite_pair_boundary
#print axioms Unified.Local18.finite_pair_boundary
#check Unified.Local18.gap_zero
#print axioms Unified.Local18.gap_zero
#check Unified.Local18.pair_hit
#print axioms Unified.Local18.pair_hit
#check Unified.Shift.recover_spec
#print axioms Unified.Shift.recover_spec
#check convex_closedConvexHull
#print axioms convex_closedConvexHull
#check Convex.isPreconnected
#print axioms Convex.isPreconnected
#check Set.le_encard_iff_exists_fin_injective
#print axioms Set.le_encard_iff_exists_fin_injective
