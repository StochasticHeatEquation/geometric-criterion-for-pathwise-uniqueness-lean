import Unified.Theory10.Retained
import Mathlib.MeasureTheory.Measure.GiryMonad

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F) {ι : Type*}

/-- Events admitting a representative in a given sigma field, modulo ambient null sets. -/
@[instance_reducible] def augmented (Q : Measure Ω) (f : MeasurableSpace Ω) :
    MeasurableSpace Ω where
  MeasurableSet' S := ∃ U, MeasurableSet[f] U ∧ S =ᵐ[Q] U
  measurableSet_empty := ⟨∅,MeasurableSet.empty,EventuallyEqSet.rfl⟩
  measurableSet_compl := by
    rintro S ⟨U,hu,he⟩
    refine ⟨Uᶜ,hu.compl,?_⟩
    filter_upwards [he] with ω h
    exact not_congr h
  measurableSet_iUnion := by
    intro S h
    choose U hu he using h
    refine ⟨⋃ n, U n, MeasurableSet.iUnion hu,?_⟩
    filter_upwards [ae_all_iff.mpr he] with ω hw
    simp only [mem_iUnion]
    exact exists_congr hw

def usualPast (F : Filtration ℝ≥0 m) (Q : Measure Ω) (r : ℝ≥0) :=
  ⨅ s > r, augmented Q (F s)

theorem separated (B : Window a) (r : ℝ≥0) (A : ι → Window a)
    (hf : ∀ i, ∃ s > r, ∀ p ∈ (A i).carrier, s < p.1)
    (hd : ∀ i, Disjoint B.carrier (A i).carrier)
    {S : Set Ω} (hs : MeasurableSet[usualPast F (P[|absent D B]) r] S)
    {V : Set (ι → ℕ)} (hv : MeasurableSet V) :
    (P[|absent D B]) (S ∩ profile D.count A ⁻¹' V) =
      (P[|absent D B]) S * P (profile D.count A ⁻¹' V) := by
  classical
  let Q := P[|absent D B]
  haveI : IsProbabilityMeasure Q := cond_isProbabilityMeasure (absent_pos D B).ne'
  let X := profile D.count A
  have hm : Measurable X := measurable_pi_iff.mpr fun _ => D.measurable _
  have gap (J : Finset ι) : ∃ s > r, ∀ i ∈ J, ∀ p ∈ (A i).carrier, s < p.1 := by
    induction J using Finset.induction_on with
    | empty =>
      obtain ⟨s,h⟩ := exists_gt r
      exact ⟨s,h,by simp⟩
    | @insert i J _ ih =>
      obtain ⟨s,hs',h⟩ := ih
      obtain ⟨t,ht,k⟩ := hf i
      refine ⟨min s t,lt_min hs' ht,?_⟩
      intro j hj p hp
      rcases Finset.mem_insert.mp hj with e|hj
      · subst j
        exact lt_of_le_of_lt (min_le_right _ _) (k p hp)
      exact lt_of_le_of_lt (min_le_left _ _) (h j hj p hp)
  have eq : (Q.restrict S).map X = Q S • P.map X := by
    apply IsProjectiveLimit.unique (P := fun J : Finset ι =>
      (Q.restrict S).map (fun ω (j : J) => D.count (A j.val) ω))
    · intro J
      rw [Measure.map_map (Finset.measurable_restrict J) hm]
      rfl
    · intro J
      rw [Measure.map_smul _ (Finset.measurable_restrict J).aemeasurable, Measure.map_map (Finset.measurable_restrict J) hm]
      let Y := profile D.count (fun j : J => A j.val)
      have hy : Measurable Y := measurable_pi_iff.mpr fun _ => D.measurable _
      change Q S • P.map Y = (Q.restrict S).map Y
      ext U hu
      rw [smul_apply, smul_eq_mul, Measure.map_apply hy hu, Measure.map_apply hy hu,
        Measure.restrict_apply (hy hu), inter_comm]
      obtain ⟨s,hrs,h⟩ := gap J
      have hrep : MeasurableSet[augmented Q (F s)] S :=
        (iInf₂_le s hrs : usualPast F Q r ≤ augmented Q (F s)) _ hs
      obtain ⟨T,ht,he⟩ := hrep
      have hint : S ∩ Y ⁻¹' U =ᵐ[Q] T ∩ Y ⁻¹' U := by
        filter_upwards [he] with ω hw
        exact and_congr_left fun _ => hw
      rw [measure_congr hint, measure_congr he]
      exact (retained D B s (fun j : J => A j.val) (fun j => h _ j.property)
        (fun j => hd j.val) ht hu).symm
  have h := congrArg (fun μ : Measure (ι → ℕ) => μ V) eq
  change (Q.restrict S).map X V = (Q S • P.map X) V at h
  rw [smul_apply, smul_eq_mul, Measure.map_apply hm hv, Measure.map_apply hm hv,
    Measure.restrict_apply (hm hv), inter_comm] at h
  exact h


/-- Joint law of the actual restricted random measure, including infinite-activity
regions. Only countably many version equalities are used for each evaluation. -/
theorem usual_restriction (B : Window a) (r : ℝ≥0) (W : Set Point) (hw : MeasurableSet W)
    (hf : ∀ p ∈ W, r < p.1) (hd : Disjoint B.carrier W)
    {S : Set Ω} (hs : MeasurableSet[usualPast F (P[|absent D B]) r] S)
    {V : Set (Measure Point)} (hv : MeasurableSet V) :
    (P[|absent D B]) (S ∩ {ω | (D.N ω).restrict W ∈ V}) =
      (P[|absent D B]) S * P {ω | (D.N ω).restrict W ∈ V} := by
  let Q := P[|absent D B]
  let I := {C : Window a // Disjoint B.carrier C.carrier ∧
    ∃ s > r, ∀ p ∈ C.carrier, s < p.1}
  let A := fun i : I => i.val
  let X := profile D.count A
  let Y := fun ω => (D.N ω).restrict W
  have hy : Measurable[augmented P (MeasurableSpace.comap X inferInstance)] Y := by
    refine Measure.measurable_of_measurable_coe Y fun U hu => ?_
    obtain ⟨s,ha,hr,ht⟩ := exists_seq_strictAnti_tendsto r
    let C (n : ℕ) : Window a :=
      ⟨(U ∩ W) ∩ {p | s n < p.1} ∩ spanningSets (intensity a) n,
       ((hu.inter hw).inter (measurable_fst measurableSet_Ioi)).inter
         (measurableSet_spanningSets _ _),
       ne_top_of_le_ne_top (measure_spanningSets_lt_top _ _).ne (measure_mono inter_subset_right)⟩
    let j : ℕ → I := fun n => ⟨C n, hd.mono_right (fun _ hp => hp.1.1.2),
      s n, hr n, fun _ hp => hp.1.2⟩
    have mono : Monotone (fun n => (C n).carrier) := by
      intro n k h p hp
      exact ⟨⟨hp.1.1,lt_of_le_of_lt (ha.antitone h) hp.1.2⟩,
        monotone_spanningSets _ h hp.2⟩
    have he : (⋃ n, (C n).carrier) = U ∩ W := by
      refine Subset.antisymm (iUnion_subset fun n _ hp => hp.1.1) ?_
      intro p hp
      obtain ⟨k,hk⟩ := mem_iUnion.mp (show p ∈ ⋃ n, spanningSets (intensity a) n by
        rw [iUnion_spanningSets]; trivial)
      obtain ⟨n,hn,hnk⟩ := ((ht.eventually (gt_mem_nhds (hf p hp.2))).and
        (eventually_ge_atTop k)).exists
      exact mem_iUnion.mpr ⟨n,⟨hp,hn⟩,monotone_spanningSets _ hnk hk⟩
    let Z := fun x : I → ℕ => ⨆ n, (x (j n) : ℝ≥0∞)
    have hz : Measurable Z := Measurable.iSup fun n =>
      (measurable_of_countable (f := fun k : ℕ => (k : ℝ≥0∞))).comp (measurable_pi_apply (j n))
    intro L hl
    refine ⟨X ⁻¹' (Z ⁻¹' L),⟨_,hz hl,rfl⟩,?_⟩
    filter_upwards [ae_all_iff.mpr fun n => D.version (C n)] with ω hω
    have e : Y ω U = Z (X ω) := by
      have e' := mono.measure_iUnion (μ := D.N ω)
      rw [he] at e'
      exact (Measure.restrict_apply hu).trans (e'.trans (iSup_congr hω))
    exact iff_of_eq (congrArg (· ∈ L) e)
  obtain ⟨U,hu,he⟩ := hy hv
  obtain ⟨L,hl,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hu
  have hq : Y ⁻¹' V =ᵐ[Q] X ⁻¹' L := he.filter_mono
    cond_absolutelyContinuous.ae_le
  change Q (S ∩ Y ⁻¹' V) = Q S * P (Y ⁻¹' V)
  rw [measure_congr (EventuallyEqSet.rfl.inter hq), measure_congr he]
  exact separated D B r A (fun i => i.property.2) (fun i => i.property.1) hs hl

end Unified.Theory10
#print axioms Unified.Theory10.separated
#print axioms Unified.Theory10.usual_restriction

namespace Unified.Theory10
open Unified.Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)

def upperBand (a : Index) (T : ℝ≥0) {U : Set ℝ} (hu : MeasurableSet U)
    (hb : Bornology.IsBounded U) {M : ℝ} (hm : 0 < M) : Window a where
  carrier := Ioc 0 T ×ˢ U ×ˢ Ioi M
  measurable := measurableSet_Ioc.prod (hu.prod measurableSet_Ioi)
  finite := by
    have hz : marks a (Ioi M) < ∞ := by
      have h : IntegrableOn (fun _ => (1 : ℝ)) (Ioi M) (marks a) := by
        simpa using (large_moment_iff a 0 hm).mpr (zero_lt_one.trans a.property.1)
      rw [integrableOn_const_iff] at h
      simpa using h
    have ht : ((volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ)) (Ioc 0 T) < ∞ := by
      refine lt_of_le_of_lt (Measure.comap_apply_le _ _ measurableSet_Ioc.nullMeasurableSet) ?_
      refine lt_of_le_of_lt (measure_mono (t := Icc (0:ℝ) (T:ℝ)) ?_) isCompact_Icc.measure_lt_top
      rintro _ ⟨t,h,rfl⟩
      exact ⟨t.val_nonneg,show (t:ℝ) ≤ T from h.2⟩
    rw [intensity_rectangle]
    exact ENNReal.mul_ne_top ht.ne (ENNReal.mul_ne_top hb.measure_lt_top.ne hz.ne)

/-- Stable cap with the original endpoint convention and the usual conditional past. -/
theorem cap_law (T r : ℝ≥0) {U : Set ℝ} (hu : MeasurableSet U)
    (hb : Bornology.IsBounded U) {M : ℝ} (hm : 0 < M)
    {S : Set Ω} (hs : MeasurableSet[usualPast F
      (P[|absent D (upperBand a T hu hb hm)]) r] S)
    {V : Set (Measure Point)} (hv : MeasurableSet V) :
    let B := upperBand a T hu hb hm
    let W := Ioc r T ×ˢ U ×ˢ Ioc 0 M
    0 < P (absent D B) ∧
    (P[|absent D B]) (S ∩ {ω | (D.N ω).restrict W ∈ V}) =
      (P[|absent D B]) S * P {ω | (D.N ω).restrict W ∈ V} := by
  refine ⟨absent_pos D _,usual_restriction D _ r _
    (measurableSet_Ioc.prod (hu.prod measurableSet_Ioc)) (fun _ h => h.1.1) ?_ hs hv⟩
  exact disjoint_left.mpr fun p h k => (not_lt_of_ge (show p.2.2 ≤ M from k.2.2.2)) h.2.2

end Unified.Theory10
#print axioms Unified.Theory10.cap_law
