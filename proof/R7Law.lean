import R5StableResult
import DS5Natural
import Unified.RenewMeasure
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Unified Unified.Stable
open scoped NNReal ENNReal
namespace DotCM.Fields
variable {Ω Λ : Type*} [m : MeasurableSpace Ω] [l : MeasurableSpace Λ]
    {P : Measure Ω} {Q : Measure Λ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 l} {a : Index}
    (D : MarkedPRM a P F) (E : MarkedPRM a Q G)

open Unified.Shift Classical
variable {ι : Type*}
section
variable [Fintype ι] (A : ι → Window a)
theorem counts_finite : P.map (fun ω i => D.count (A i) ω) =
    Q.map (fun ω i => E.count (A i) ω) := by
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

theorem counts_equal (A : ι → Window a) : P.map (profile D.count A) = Q.map (profile E.count A) := by
  apply IsProjectiveLimit.unique (P := fun J : Finset ι =>
    P.map (fun ω (j : J) => D.count (A j.val) ω))
  · intro J
    rw [Measure.map_map (Finset.measurable_restrict J)
      (show Measurable (profile D.count A) from measurable_pi_iff.mpr fun _ => D.measurable _)]
    rfl
  · intro J
    rw [Measure.map_map (Finset.measurable_restrict J)
      (show Measurable (profile E.count A) from measurable_pi_iff.mpr fun _ => E.measurable _)]
    exact counts_finite E D (fun j : J => A j.val)


@[instance_reducible] def twoEvents : MeasurableSpace (Measure Point) where
  MeasurableSet' A := ∃ B : Set (Window a → ℕ), MeasurableSet B ∧
    D.N ⁻¹' A =ᵐ[P] profile D.count id ⁻¹' B ∧ E.N ⁻¹' A =ᵐ[Q] profile E.count id ⁻¹' B
  measurableSet_empty := ⟨∅, MeasurableSet.empty, EventuallyEqSet.rfl, EventuallyEqSet.rfl⟩
  measurableSet_compl _ := by
    rintro ⟨B,hB,h,k⟩
    refine ⟨Bᶜ,hB.compl,?_,?_⟩
    · filter_upwards [h] with ω hw
      exact not_congr hw
    · filter_upwards [k] with ω hw
      exact not_congr hw
  measurableSet_iUnion f h := by
    choose B hB he he' using h
    refine ⟨⋃ n, B n, MeasurableSet.iUnion hB,?_,?_⟩
    · filter_upwards [ae_all_iff.mpr he] with ω hw
      simp only [preimage_iUnion,Set.mem_iUnion]
      exact exists_congr fun i => hw i
    · filter_upwards [ae_all_iff.mpr he'] with ω hw
      simp only [preimage_iUnion,Set.mem_iUnion]
      exact exists_congr fun i => hw i

theorem event_codes {S : Set Point} (hs : MeasurableSet S) (V : Set ℝ≥0∞) :
    let A := fun n : ℕ => (⟨S ∩ spanningSets (intensity a) n,
      hs.inter (measurableSet_spanningSets _ _),
      ne_top_of_le_ne_top (measure_spanningSets_lt_top _ _).ne (measure_mono inter_subset_right)⟩ : Window a)
    let f := fun x : Window a → ℕ => ⨆ n : ℕ, (x (A n) : ℝ≥0∞)
    D.N ⁻¹' ((fun M : Measure Point => M S) ⁻¹' V) =ᵐ[P] profile D.count id ⁻¹' (f ⁻¹' V) := by
  intro A f
  filter_upwards [ae_all_iff.mpr fun n => D.version (A n)] with ω hw
  have h : D.N ω S = f (profile D.count id ω) := by
    have hi : Monotone (fun n => (A n).carrier) :=
      fun _ _ hnm => inter_subset_inter_right _ (monotone_spanningSets _ hnm)
    have he : (⋃ n, (A n).carrier) = S := by
      simp only [A, ← inter_iUnion, iUnion_spanningSets, inter_univ]
    have hl := hi.measure_iUnion (μ := D.N ω)
    rw [he] at hl
    exact hl.trans (iSup_congr hw)
  exact iff_of_eq (congrArg (· ∈ V) h)

theorem configuration_law : P.map D.N = Q.map E.N := by
  have le : (inferInstance : MeasurableSpace (Measure Point)) ≤ twoEvents D E := by
    refine iSup₂_le fun S hS => ?_
    intro U hU
    obtain ⟨V,hV,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hU
    let A (n : ℕ) : Window a := ⟨S ∩ spanningSets (intensity a) n,
      hS.inter (measurableSet_spanningSets _ _),
      ne_top_of_le_ne_top (measure_spanningSets_lt_top _ _).ne (measure_mono inter_subset_right)⟩
    let f := fun x : Window a → ℕ => ⨆ n : ℕ, (x (A n) : ℝ≥0∞)
    have hm : Measurable f := Measurable.iSup fun n =>
      (measurable_of_countable (f := fun k : ℕ => (k:ℝ≥0∞))).comp (measurable_pi_apply (A n))
    exact ⟨f ⁻¹' V,hm hV,event_codes D hS V,event_codes E hS V⟩
  ext A hA
  obtain ⟨B,hB,h,k⟩ := le A hA
  have hd : Measurable (profile D.count id) := measurable_pi_iff.mpr fun _ => D.measurable _
  have he : Measurable (profile E.count id) := measurable_pi_iff.mpr fun _ => E.measurable _
  rw [Measure.map_apply (Measure.measurable_of_measurable_coe _ D.eval) hA,
    Measure.map_apply (Measure.measurable_of_measurable_coe _ E.eval) hA,
    measure_congr h,measure_congr k, ← Measure.map_apply hd hB,
    ← Measure.map_apply he hB,counts_equal D E id]

end DotCM.Fields
#check @DotCM.Fields.counts_finite
#print axioms DotCM.Fields.counts_finite
#check @DotCM.Fields.counts_equal
#print axioms DotCM.Fields.counts_equal
#check @DotCM.Fields.event_codes
#print axioms DotCM.Fields.event_codes
#check @DotCM.Fields.configuration_law
#print axioms DotCM.Fields.configuration_law
