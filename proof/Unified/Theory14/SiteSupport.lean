import Unified.Theory14.SiteAtoms

open MeasureTheory ProbabilityTheory Set Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Dual

variable {D : Finset ℤ} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {L : Model D} {T : ℝ≥0}
  {N : ℤ → Ω → Measure Raw}

/-- The support of an integer-valued finite window is finite. The upper
bound on singleton masses then identifies the measure with counting measure. -/
theorem count_support {μ : Measure Raw} {B : Set Raw} {n : ℕ}
    (mb : MeasurableSet B) (hm : μ B = n)
    (ha : ∀ᵐ p ∂μ, p ∈ B → 1 ≤ μ {p}) (hu : ∀ p, μ {p} ≤ 1) :
    (B ∩ {p | 1 ≤ μ {p}}).Finite ∧ Measure.count (B ∩ {p | 1 ≤ μ {p}}) = μ B := by
  classical
  let S := B ∩ {p | 1 ≤ μ {p}}
  have hr : ∀ᵐ p ∂μ.restrict B, 1 ≤ μ.restrict B {p} := by
    apply (ae_restrict_iff' mb).mpr
    filter_upwards [ha] with p hp hb
    rw [Measure.restrict_apply (measurableSet_singleton _),
      inter_eq_self_of_subset_left (singleton_subset_iff.mpr hb)]
    exact hp hb
  have hf : S.Finite := by
    have h : (μ.restrict B) (id '' B) = n := by
      rw [image_id,Measure.restrict_apply mb,inter_self,hm]
    apply (finite_atoms (MarkedPRM.forall_atoms_of_ae hr) MeasurableEmbedding.id B n h).subset
    intro p hp
    refine ⟨?_,hp.1⟩
    change μ.restrict B {p} ≠ 0
    rw [Measure.restrict_apply (measurableSet_singleton _),
      inter_eq_self_of_subset_left (singleton_subset_iff.mpr hp.1)]
    exact (zero_lt_one.trans_le hp.2).ne'
  have hs : μ B = μ S := by
    apply measure_congr
    filter_upwards [ha] with p hp
    exact ⟨fun h => ⟨h,hp h⟩,fun h => h.1⟩
  refine ⟨hf,?_⟩
  change Measure.count S = μ B
  rw [hs,← hf.coe_toFinset,← sum_measure_singleton,← sum_measure_singleton]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Measure.count_singleton]
  exact le_antisymm (hf.mem_toFinset.mp hp).2 (hu p)

def supportAt (N : ℤ → Ω → Measure Raw) (ω : Ω) (i : ↥D) (B : Set (Mark D)) : Set Raw :=
  sectionAt i B ∩ {p | 1 ≤ N i.val ω {p}}

omit [MeasurableSpace Ω] in
theorem count_tags (ω : Ω) (B : Set (Mark D))
    (hf : ∀ i : ↥D, (supportAt N ω i B).Finite) :
    Measure.count (B ∩ points D N ω) = ∑ i : ↥D, Measure.count (supportAt N ω i B) := by
  let U (i : ↥D) := Prod.mk i '' supportAt N ω i B
  have he : B ∩ points D N ω = ⋃ i ∈ (Finset.univ : Finset ↥D), U i := by
    ext p
    constructor
    · intro hp
      exact mem_iUnion₂.mpr ⟨p.1,Finset.mem_univ _,p.2,⟨hp.1,hp.2⟩,rfl⟩
    · intro hp
      obtain ⟨i,_,q,hq,rfl⟩ := mem_iUnion₂.mp hp
      exact ⟨hq.1,hq.2⟩
  have hd : PairwiseDisjoint (↑(Finset.univ : Finset ↥D)) U := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    rintro _ ⟨p,_,rfl⟩ ⟨q,_,h⟩
    exact hij (congrArg Prod.fst h.symm)
  rw [he,measure_biUnion_finset hd (fun i _ => ((hf i).image (Prod.mk i)).measurableSet)]
  exact Finset.sum_congr rfl fun i _ =>
    Measure.count_injective_image (fun _ _ h => congrArg Prod.snd h) _

variable (H : SitePRM P L T N)
include H

theorem SitePRM.support_version {B : Set (Mark D)} (mb : MeasurableSet B)
    (fb : intensity L T B ≠ ∞) :
    ∀ᵐ ω ∂P, Measure.count (B ∩ points D N ω) = (total D N B ω : ℝ≥0∞) := by
  have hv (i : ↥D) := H.version i (section_meas i mb) (section_fin i mb fb)
  have ha (i : ↥D) := H.atomic_window i (section_meas i mb) (section_fin i mb fb)
  filter_upwards [ae_all_iff.mpr hv,ae_all_iff.mpr ha,H.no_multiple,H.mass_version mb fb]
    with ω hw hu h1 he
  have eq (i : ↥D) := count_support (section_meas i mb) (hw i) (hu i) (h1 i)
  rw [count_tags ω B (fun i => (eq i).1),← he]
  exact Finset.sum_congr rfl fun i _ => (eq i).2

/-- Build the previously required Input directly from the independent
random measures, without any additional support or independence hypotheses. -/
def SitePRM.input : Input P (intensity L T) (points D N) where
  count := total D N
  meas _ mb _ := H.meas_total mb
  version _ mb fb := H.support_version mb fb
  law _ mb fb := H.law_total mb fb
  disj _ B mb fb hd := H.disjoint_total B mb fb hd

theorem SitePRM.time_simple : ∀ᵐ ω ∂P, InjOn time (points D N ω) :=
  simple H.input

end Unified.Theory14.Dual
