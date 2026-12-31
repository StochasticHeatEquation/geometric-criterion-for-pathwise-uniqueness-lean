import Actual.Stabilize
open MeasureTheory SheTheorem Filter Set Unified Unified.Absorption
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Driven
variable {p : Scheme} {h u v : Profile} {t r : ℝ}
open Stable ProbabilityTheory
variable {M M' : Tape} {μ : FiniteMeasure ℝ} {d : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {P : Measure Ω}
    [IsProbabilityMeasure P] {α : Index} {k : ℕ} (D : MarkedPRM α P F) (L : Limit.Layer α k)

open TopologicalSpace

def sector (k : ℕ) (t : ℝ≥0) :=
  {z : Point | 0 < z.1 ∧ z.1 < t ∧ |z.2.1| ≤ k}

theorem sector_meas (k : ℕ) (t : ℝ≥0) : MeasurableSet (sector k t) :=
  (measurableSet_lt (measurable_const (a:=(0:ℝ≥0))) measurable_fst).inter
    ((measurableSet_lt measurable_fst (measurable_const (a:=t))).inter
      (measurableSet_le ((continuous_abs : Continuous (fun x : ℝ => |x|)).measurable.comp
        (measurable_fst.comp measurable_snd)) (measurable_const (a:=(k:ℝ)))))

theorem region_meas (k : ℕ) (t : ℝ≥0) : MeasurableSet (region k t) :=
  (measurable_fst measurableSet_Ioc).inter
    (measurableSet_le ((continuous_abs : Continuous (fun x : ℝ => |x|)).measurable.comp
      (measurable_fst.comp measurable_snd)) (measurable_const (a:=(k:ℝ))))

def clean (k : ℕ) (ν : Measure Point) : Measure Point := by
  classical
  exact if Boxes k ν then ν else 0

theorem clean_eq {ν : Measure Point} (h : Boxes k ν) : clean k ν = ν := by
  classical
  exact ite_eq_left h

def history (k : ℕ) (ν : Measure Point) (t : ℝ≥0) : Tape :=
  ⟨(clean k ν).restrict (sector k t),⟨by
    rw [Measure.restrict_apply_univ]
    apply lt_of_le_of_lt (measure_mono (show sector k t ⊆ region k t from
      fun z hz => ⟨⟨hz.1,hz.2.1.le⟩,hz.2.2⟩))
    unfold clean
    split
    · exact lt_top_iff_ne_top.mpr (‹Boxes k ν›.2.1 _)
    simp⟩⟩

def observed (ω : Ω) := Limit.select L (D.N ω)

/-- Counts on observation sets known by t. Uses versions from the original
Poisson filtration and completeness, including the exceptional configurations. -/
theorem known [F.IsComplete P] (t : ℝ≥0) (s : Set Point) (hs : MeasurableSet s) :
    Measurable[F t] (fun ω => clean k (observed D L ω) (s ∩ region k t)) := by
  let U := s ∩ region k t
  have hU := hs.inter (region_meas k t)
  have hf := ne_top_of_le_ne_top ((Limit.boxes D L).2.2.1 t)
    (measure_mono (inter_subset_right (s:=s)))
  let A := Limit.pullWindow L U hU hf
  have hm : Measurable[F t] (fun ω => (D.count A ω : ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp (D.past t A fun z hz => hz.1.2.1.2)
  intro B hB
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P) (hm hB)
  filter_upwards [(Limit.boxes D L).1,(Limit.counts D L U hU hf).1] with ω hw he
  simp only [mem_preimage,observed,clean_eq hw]
  exact iff_of_eq (congrArg (fun x => x ∈ B) he)

theorem history_eval (k : ℕ) (ν : Measure Point) (t : ℝ≥0)
    (s : Set Point) (hs : MeasurableSet s) :
    (history k ν t : Measure Point) s = ⨆ i : ℕ,
      if denseSeq ℝ≥0 i < t then clean k ν (s ∩ region k (denseSeq ℝ≥0 i)) else 0 := by
  let q := denseSeq ℝ≥0
  let B := fun i => if q i < t then s ∩ region k (q i) else ∅
  have h : (⋃ i, B i) = s ∩ sector k t := by
    ext z
    rw [mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      unfold B at hi
      split at hi
      · exact ⟨hi.1,hi.2.1.1,hi.2.1.2.trans_lt ‹q i < t›,hi.2.2⟩
      · contradiction
    rintro ⟨hz,hz',ht,hy⟩
    obtain ⟨_,⟨i,rfl⟩,hi,hi'⟩ := (denseRange_denseSeq ℝ≥0).exists_between ht
    exact ⟨i,by rw [show B i = _ from ite_eq_left hi']; exact ⟨hz,⟨hz',hi.le⟩,hy⟩⟩
  have hd : Directed (· ⊆ ·) B := by
    have hle (i j) (hi : q i < t) (hj : q j < t) (hij : q i ≤ q j) : B i ⊆ B j := by
      simp only [B,hi,hj,ite_true]
      exact fun z hz => ⟨hz.1,⟨hz.2.1.1,hz.2.1.2.trans hij⟩,hz.2.2⟩
    intro i j
    by_cases hi : q i < t
    · by_cases hj : q j < t
      · rcases le_total (q i) (q j) with hh|hh
        · exact ⟨j,hle i j hi hj hh,Subset.rfl⟩
        · exact ⟨i,Subset.rfl,hle j i hj hi hh⟩
      exact ⟨i,Subset.rfl,by simp [B,hj]⟩
    exact ⟨j,by simp [B,hi],Subset.rfl⟩
  change (clean k ν).restrict (sector k t) s = _
  rw [Measure.restrict_apply hs,← h,hd.measure_iUnion]
  apply iSup_congr
  intro i
  by_cases hi : q i < t <;> simp [B,← show q = denseSeq ℝ≥0 from rfl,hi]

theorem history_pred_of_known (G : Filtration ℝ≥0 m)
    (hG : ∀ t s, MeasurableSet s → Measurable[G t] (fun ω => clean k (observed D L ω) (s ∩ region k t))) :
    Measurable[G.predictable] (fun z : ℝ≥0 × Ω => history k (observed D L z.2) z.1) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := G.predictable
  apply Measurable.subtype_mk
  apply Measure.measurable_measure.mpr
  intro s hs
  simp_rw [show ∀ z : ℝ≥0 × Ω, (clean k (observed D L z.2)).restrict (sector k z.1) s =
    (history k (observed D L z.2) z.1 : Measure Point) s from fun _ => rfl]
  simp_rw [history_eval k _ _ s hs]
  apply Measurable.iSup
  intro i
  let r := denseSeq ℝ≥0 i
  let f := fun ω => clean k (observed D L ω) (s ∩ region k r)
  have hm : Measurable[G r] f := hG r s hs
  intro B hB
  by_cases h0 : (0:ℝ≥0∞) ∈ B
  · convert (measurableSet_predictable_Ioi_prod (𝓕:=G) (i:=r) (hm hB.compl)).compl using 1
    ext z
    change (if r < z.1 then f z.2 else 0) ∈ B ↔ _
    by_cases h : r < z.1 <;> simp [h,h0]
  convert measurableSet_predictable_Ioi_prod (𝓕:=G) (i:=r) (hm hB) using 1
  ext z
  change (if r < z.1 then f z.2 else 0) ∈ B ↔ _
  by_cases h : r < z.1 <;> simp [h,h0]

theorem history_pred [F.IsComplete P] :
    Measurable[F.predictable] (fun z : ℝ≥0 × Ω => history k (observed D L z.2) z.1) :=
  history_pred_of_known D L F (known D L)

def generated (p : Scheme) (μ : FiniteMeasure ℝ) (d : ℝ) : Paths.Field Ω :=
  fun t ω x => (field p μ d (history k (observed D L ω) t) t x).toNNReal

theorem generated_pred [F.IsComplete P] (p : Scheme) (μ : FiniteMeasure ℝ) (d : ℝ) :
    Paths.PredictableField F.predictable (generated D L p μ d) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let g := fun z : (ℝ≥0 × Ω) × ℝ => (history k (observed D L z.1.2) z.1.1,(z.1.1:ℝ),z.2)
  have hm : Measurable g :=
    (((history_pred D L).comp measurable_fst).prodMk
      ((NNReal.continuous_coe.measurable.comp ((Picard.predictable_time (F:=F)).comp
        measurable_fst)).prodMk measurable_snd))
  exact measurable_real_toNNReal.comp ((field_meas p μ d).comp (f:=g) hm)

end SHEClosed.Actual.Driven
