import SHEUnified.R3.GlobalSource

open MeasureTheory Set Unified.Theory14
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R3

variable {Ω : Type} {D : Finset ℤ} {L : Dual.Model D} {N : ℤ → Ω → Measure Dual.Raw}
    {ω : Ω} {A B : Set Dual.Raw} {μ : Measure Dual.Raw} {l : List Dual.Raw}

/-- A list for a restricted measure also records the corresponding
intersection in the original measure, including all unit masses. -/
theorem records_intersection (hb : MeasurableSet B) (h : Events.Records (μ.restrict B) A l) :
    Events.Records μ (A ∩ B) l := by
  have eq (p : Dual.Raw) (hp : p ∈ B) : μ.restrict B {p} = μ {p} := by
    rw [Measure.restrict_apply' hb,inter_eq_self_of_subset_left (singleton_subset_iff.mpr hp)]
  have mem (p : Dual.Raw) (hp : 1 ≤ μ.restrict B {p}) : p ∈ B := by
    by_contra hn
    rw [Measure.restrict_apply' hb,singleton_inter_eq_empty.mpr hn,measure_empty] at hp
    exact (zero_lt_one : (0 : ℝ≥0∞) < 1).not_ge hp
  refine ⟨h.ordered,?_,?_,?_⟩
  · intro p
    rw [h.mem]
    constructor
    · rintro ⟨ha,hn⟩
      have hp := mem p hn
      exact ⟨⟨ha,hp⟩,(eq p hp) ▸ hn⟩
    · rintro ⟨⟨ha,hp⟩,hn⟩
      exact ⟨ha,by rwa [eq p hp]⟩
  · intro p hp
    exact (eq p (mem p ((h.mem p).mp hp).2)).symm.trans (h.unit p hp)
  · filter_upwards [(ae_restrict_iff' hb).mp h.support] with p hp ha
    rw [← eq p ha.2]
    exact hp ha.2 ha.1

theorem read_intersection (μ : Measure Dual.Raw) (A : Set Dual.Raw) (hb : MeasurableSet B) :
    Events.read (μ.restrict B) A = Events.read μ (A ∩ B) := by
  classical
  apply congrArg Events.decode
  funext U
  rw [Measure.restrict_apply' hb,inter_assoc]

/-- A single path predicate, simultaneous in all real times and caps.
The measure in the conclusion is the untruncated original driver. -/
def WindowRecords (D : Finset ℤ) (N : ℤ → Ω → Measure Dual.Raw) (ω : Ω) : Prop :=
  ∀ (i : ↥D) (t : ℝ≥0) (b : ℝ), Events.Records (N i.val ω) (Events.box b ∩ Source.past t)
    (Events.read (window t N i.val ω) (Events.box b))

theorem all_windows [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (H : ∀ T : ℝ≥0, Dual.SitePRM P L T (Dual.positive (window T N))) :
    ∀ᵐ ω ∂P, WindowRecords D N ω := by
  have hc := ae_all_iff.mpr fun i : ↥D => ae_all_iff.mpr fun n : ℕ =>
    ae_all_iff.mpr fun k : ℕ => Events.site_records (H (n : ℝ≥0)) i (k : ℝ)
  filter_upwards [hc] with ω hr i t b
  obtain ⟨n,hn⟩ := exists_nat_ge t
  obtain ⟨k,hk⟩ := exists_nat_ge b
  have h₁ := records_intersection Dual.axis_meas (hr i n k)
  have hsub : Events.box (k : ℝ) ⊆ Dual.positiveAxis :=
    fun _ h => ⟨mem_univ _,mem_univ _,h.1⟩
  rw [inter_eq_self_of_subset_left hsub] at h₁
  have h₂ := records_intersection (Source.past_meas (n : ℝ≥0)) h₁
  have h₃ := h₂.select (Events.box b ∩ Source.past t)
  have hs : Events.box b ∩ Source.past t ⊆ Events.box (k : ℝ) ∩ Source.past (n : ℝ≥0) :=
    fun _ h => ⟨⟨h.1.1,h.1.2.trans hk⟩,le_trans h.2 hn⟩
  rw [inter_eq_self_of_subset_right hs] at h₃
  rw [window,read_intersection _ _ (Source.past_meas t),h₃.read_eq]
  exact h₃

/-- The cap only has to dominate the acceptance level on this path
and on the observed part of the time axis. -/
theorem accepted_window (H : WindowRecords D N ω) (i : ↥D)
    {q : ℝ≥0 × Ω → ℝ} {b : ℝ} {s : ℝ≥0} (hb : ∀ r ≤ s, q (r,ω) ≤ b) :
    Events.Records (N i.val ω) (Events.accept q ω ∩ Source.past s)
      (Events.acceptedList (window s N i.val) b q ω) := by
  have h := (H i s b).select (Events.accept q ω)
  have he : (Events.box b ∩ Source.past s) ∩ Events.accept q ω =
      Events.accept q ω ∩ Source.past s := by
    ext p
    exact ⟨fun h => ⟨h.2,h.1.2⟩,
      fun h => ⟨⟨⟨h.1.1,h.1.2.trans (hb _ h.2)⟩,h.2⟩,h.1⟩⟩
  rw [he] at h
  exact h

/-- Agreement through the earlier horizon includes marks at that
horizon. The two finite lists may have distinct deterministic caps. -/
theorem accepted_prefix (H : WindowRecords D N ω) (i : ↥D)
    {q v : ℝ≥0 × Ω → ℝ} {b c : ℝ} {s t : ℝ≥0} (hst : s ≤ t)
    (hb : ∀ r ≤ s, q (r,ω) ≤ b) (hc : ∀ r ≤ t, v (r,ω) ≤ c)
    (he : ∀ r ≤ s, q (r,ω) = v (r,ω)) :
    Events.acceptedList (window s N i.val) b q ω =
    Events.select (Source.past s) (Events.acceptedList (window t N i.val) c v ω) := by
  have hs := accepted_window H i hb
  have ht := (accepted_window H i hc).select (Source.past s)
  have heq : (Events.accept v ω ∩ Source.past t) ∩ Source.past s =
      Events.accept q ω ∩ Source.past s := by
    ext p
    constructor
    · rintro ⟨⟨⟨ha,hv⟩,_⟩,hp⟩
      exact ⟨⟨ha,hv.trans (he _ hp).symm.le⟩,hp⟩
    · rintro ⟨⟨ha,hq⟩,hp⟩
      exact ⟨⟨⟨ha,hq.trans (he _ hp).le⟩,le_trans hp hst⟩,hp⟩
  rw [heq] at ht
  exact hs.read_eq.symm.trans ht.read_eq

end SHEUnified.R3
