import Unified.Theory14.CandidateList

open MeasureTheory Set Unified.Stable Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Candidates

open TopologicalSpace Unified.Theory14.Source

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {D : Finset ℤ} {T : ℝ≥0} {L : Model D}
    {N : ℤ → Ω → Measure Raw} {ω : Ω}

def Good (L : Model D) (T : ℝ≥0) (N : ℤ → Ω → Measure Raw) (ω : Ω) : Prop :=
  legal L T N ω ∧ InjOn time (points D N ω) ∧
    ∀ (i : ↥D) (n : ℕ), Events.Records (N i.val ω) (Events.box n)
      (Events.read (N i.val ω) (Events.box n))

theorem good_ae (H : SitePRM P L T N) : ∀ᵐ ω ∂P, Good L T N ω := by
  filter_upwards [H.legal_ae,H.time_simple,ae_all_iff.mpr fun i : ↥D =>
    ae_all_iff.mpr fun n : ℕ => Events.site_records H i n] with ω h k r
  exact ⟨h,k,r⟩

def window (b : ℝ) (t : ℝ≥0) := Events.box b ∩ past t

def candidates (D : Finset ℤ) (N : ℤ → Ω → Measure Raw) (ω : Ω) (b : ℝ) (t : ℝ≥0) :
    Set Tag := {p | p.1 ∈ D ∧ p.2 ∈ window b t ∧ 1 ≤ N p.1 ω {p.2}}

theorem box_sub {b : ℝ} {n : ℕ} (h : b < n) (t : ℝ≥0) :
    window b t ⊆ Events.box n := fun _ hp => ⟨hp.1.1,hp.1.2.trans h.le⟩

omit m in
theorem Good.finite (h : Good L T N ω) (b : ℝ) (t : ℝ≥0) :
    (candidates D N ω b t).Finite := by
  obtain ⟨n,hn⟩ := exists_nat_gt b
  let W (i : ↥D) := Events.read (N i.val ω) (Events.box n)
  have u : (⋃ i : ↥D, Prod.mk i.val '' {p | p ∈ W i}).Finite :=
    finite_iUnion fun i => (W i).finite_toSet.image _
  apply u.subset
  rintro ⟨i,p⟩ ⟨hi,hp,ha⟩
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,p,((h.2.2 ⟨i,hi⟩ n).mem p).mpr
    ⟨box_sub hn t hp,ha⟩,rfl⟩

omit m in
theorem Good.simple (h : Good L T N ω) (b : ℝ) (t : ℝ≥0) :
    InjOn stamp (candidates D N ω b t) := by
  rintro ⟨i,p⟩ ⟨hi,_,hp⟩ ⟨j,q⟩ ⟨hj,_,hq⟩ he
  have eq := h.2.1 (show (⟨i,hi⟩,p) ∈ points D N ω from hp)
    (show (⟨j,hj⟩,q) ∈ points D N ω from hq) (congrArg NNReal.toReal he)
  exact congrArg untag eq

def test (U : Tests) (i : ℤ) (b : ℝ) (t : ℝ≥0) := Prod.mk i ⁻¹' U.val ∩ window b t

open Classical in
def scan (D : Finset ℤ) (N : ℤ → Ω → Measure Raw) (b : ℝ) (t : ℝ≥0) (ω : Ω) :=
  decode fun U => if ∃ i : ↥D, N i.val ω (test U i.val b t) ≠ 0 then 1 else 0

omit m in
theorem Good.spec (h : Good L T N ω) (b : ℝ) (t : ℝ≥0) :
    Ordered (scan D N b t ω) ∧ ∀ p, p ∈ scan D N b t ω ↔ p ∈ candidates D N ω b t := by
  classical
  have hf := h.finite b t
  obtain ⟨l,hl,hm⟩ := sorted_exists hf.toFinset (by rw [hf.coe_toFinset]; exact h.simple b t)
  simp only [hf.mem_toFinset] at hm
  have eq : (fun U => if ∃ i : ↥D, N i.val ω (test U i.val b t) ≠ 0 then 1 else 0) =
      hit l := by
    funext U
    unfold hit
    congr 1
    apply propext
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨n,hn⟩ := exists_nat_gt b
      by_contra bad
      apply hi
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [(h.2.2 i n).support] with p hp hu
      exact bad ⟨(i.val,p),(hm _).mpr ⟨i.property,hu.2,hp (box_sub hn t hu.2)⟩,hu.1⟩
    · rintro ⟨⟨i,p⟩,hp,hu⟩
      obtain ⟨hi,hw,ha⟩ := (hm _).mp hp
      refine ⟨⟨i,hi⟩,fun hz => ?_⟩
      have hz' := measure_mono_null (singleton_subset_iff.mpr
        (show p ∈ test U i b t from ⟨hu,hw⟩)) hz
      exact one_ne_zero (nonpos_iff_eq_zero.mp (ha.trans hz'.le))
  rw [scan,eq,decode_hit hl]
  exact ⟨hl,hm⟩

theorem scan_past (ha : ∀ (i : ↥D) t, Measurable[F t]
    (fun ω => (N i.val ω).restrict (past t))) (b : ℝ) (t : ℝ≥0) :
    Measurable[F t] (scan D N b t) := by
  classical
  let : MeasurableSpace Ω := F t
  apply decode_meas.comp
  apply measurable_pi_iff.mpr
  intro U
  apply Measurable.ite _ measurable_const measurable_const
  rw [ofPred_exists]
  apply MeasurableSet.iUnion
  intro i
  have hm : MeasurableSet (test U i.val b t) :=
    (measurable_prodMk_left (isOpen_of_mem_countableBasis U.property).measurableSet).inter
      ((Events.box_meas b).inter (past_meas t))
  have he (ω : Ω) : N i.val ω (test U i.val b t) =
      (N i.val ω).restrict (past t) (test U i.val b t) := by
    have hs : test U i.val b t ⊆ past t := fun _ hp => hp.2.2
    rw [Measure.restrict_apply hm,inter_eq_self_of_subset_left hs]
  simp_rw [he]
  exact (measurableSet_eq_fun ((Measure.measurable_coe hm).comp (ha i t)) measurable_const).compl

end Unified.Theory14.Candidates
