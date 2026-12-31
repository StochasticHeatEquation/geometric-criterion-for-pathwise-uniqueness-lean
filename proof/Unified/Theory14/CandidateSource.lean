import Unified.Theory14.CandidateArrival

open MeasureTheory Set Unified.Stable Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Candidates

open Unified.Theory14.Source Unified.Theory14.Source.Lift

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {D : Finset ℤ} {T : ℝ≥0} {L : Model D}
    {N : ℤ → Ω → Measure Raw} {ω : Ω}

def records (L : Model D) (T : ℝ≥0) (N : ℤ → Ω → Measure Raw) (R : ℝ) :=
  book L T (positive N) (cap L R)

theorem history_records [F.IsComplete P] (H : SitePRM P L T (positive N))
    (ha : ∀ (i : ↥D) t, Measurable[F t] (fun ω => (N i.val ω).restrict (past t)))
    (R : ℝ) : History F (records L T N R) := by
  apply history_book H
  intro i t
  have hm : Measurable (fun μ : Measure Raw => μ.restrict positiveAxis) := by
    apply Measure.measurable_of_measurable_coe
    intro B mb
    simp_rw [Measure.restrict_apply mb]
    exact Measure.measurable_coe (mb.inter axis_meas)
  simp_rw [positive,Measure.restrict_comm (past_meas t)]
  exact hm.comp (ha i t)

omit m in
theorem singleton_eq {p : Point} (hp : 0 < p.2.2) (i : ℤ) :
    positive N i ω {p} = N i ω {p} := by
  have h : {p} ⊆ positiveAxis := singleton_subset_iff.mpr ⟨mem_univ _,mem_univ _,hp⟩
  rw [positive,Measure.restrict_apply' axis_meas,inter_eq_self_of_subset_left h]

omit m in
theorem Good.full_mem (h : Good L T (positive N) ω) (R : ℝ) (p : Tag) :
    p ∈ records L T N R ω ↔ p.1 ∈ D ∧ p.2.1 ∈ Ioc 0 T ∧ L.ε ≤ p.2.2.1 ∧
      p.2.2.2 ∈ Ioc 0 (cap L R) ∧ 1 ≤ N p.1 ω {p.2} := by
  rw [records,h.mem]
  constructor
  · rintro ⟨hi,hw,ha⟩
    obtain ⟨ht,hz⟩ := h.1 (⟨p.1,hi⟩,p.2) ha
    rw [singleton_eq hw.1.1] at ha
    exact ⟨hi,ht,hz,hw.1,ha⟩
  · rintro ⟨hi,ht,_,ha,hp⟩
    exact ⟨hi,⟨ha,ht.2⟩,by rwa [singleton_eq ha.1]⟩

omit m in
theorem Good.unit (h : Good L T (positive N) ω) {R : ℝ} {p : Tag}
    (hp : p ∈ records L T N R ω) : N p.1 ω {p.2} = 1 := by
  obtain ⟨hi,_,_,ha,hs⟩ := (h.full_mem R p).mp hp
  obtain ⟨n,hn⟩ := exists_nat_gt (cap L R)
  have r := h.2.2 ⟨p.1,hi⟩ n
  rw [← singleton_eq ha.1] at hs ⊢
  exact r.unit p.2 ((r.mem _).mpr ⟨⟨ha.1,ha.2.trans hn.le⟩,hs⟩)

omit m in
theorem records_lower (L : Model D) (T : ℝ≥0) (N : ℤ → Ω → Measure Raw)
    {R S : ℝ} (hr : 0 ≤ R) (hs : R ≤ S) (ω : Ω) :
    records L T N R ω = lower (cap L R) (records L T N S ω) :=
  lower_eq L T (positive N) (cap_mono L hr hs) ω

variable [P.IsComplete] {Y : Ω → Space D}
    (hy : MeasurePreserving Y P (law D (fullIntensity L T)))

theorem source_history (R : ℝ) :
    History (usual P (recorded hy.measurable)) (records L T (driver Y) R) :=
  history_records (axis_pull hy).toSite (usual_adapted hy) R

omit [P.IsComplete] in
include hy in
theorem source_spec :
    ∀ᵐ ω ∂P, ∀ R : ℝ, ∀ p : Tag,
      (p ∈ records L T (driver Y) R ω ↔
        p.1 ∈ D ∧ p.2.1 ∈ Ioc 0 T ∧ L.ε ≤ p.2.2.1 ∧ p.2.2.2 ∈ Ioc 0 (cap L R) ∧
        1 ≤ driver Y p.1 ω {p.2}) ∧
      (p ∈ records L T (driver Y) R ω → driver Y p.1 ω {p.2} = 1) := by
  filter_upwards [good_ae (axis_pull hy).toSite] with ω h R p
  exact ⟨h.full_mem R p,h.unit⟩

theorem canonical_history (L : Model D) (T : ℝ≥0) (R : ℝ) :
    let δ := fullIntensity L T
    History (usual (prob D δ) (recorded (projection_preserving D δ).measurable))
      (records L T (driver (Lift.projection D δ)) R) :=
  source_history (projection_preserving D (fullIntensity L T)) R

end Unified.Theory14.Candidates
