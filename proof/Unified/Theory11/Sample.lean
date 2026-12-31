import Unified.Theory11.Curve
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

noncomputable section
open MeasureTheory Filter Set Unified.Stable Unified.Stable.MarkedPRM
open scoped Interval NNReal ENNReal Topology
namespace Unified.Theory11

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {D : Finset ℤ} {P : Model D}
    {N : MarkedPRM α μ F} {X Y : Ω → Path D} {τ : Ω → WithTop ℝ≥0}
    {s t T : ℝ≥0} {ε M : ℝ}

variable {x y : Path D} {U : ℝ≥0} {ν : Measure Point} {C : State D}

def Live (P : Model D) (U : ℝ≥0) (ε M : ℝ) (q : Point) := ∃ i, q ∈ box P U ε M i

structure Sample (P : Model D) (U : ℝ≥0) (ε M : ℝ) (ν : Measure Point)
    (S : Finset Point) : Prop where
  support : ∀ᵐ q ∂ν, ν {q} ≠ 0
  exact_mem : ∀ q, q ∈ S ↔ ν {q} ≠ 0 ∧ Live P U ε M q
  unit : ∀ q ∈ S, ν {q} = 1
  simple : InjOn Prod.fst (S : Set Point)

theorem samples (N : MarkedPRM α μ F) (P : Model D) (T : ℝ≥0) (M : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ U ≤ T, ∃ S, Sample P U ε M (N.N ω) S := by
  classical
  let A := fun i => cellWindow P α T M i hε
  filter_upwards [N.atomic_support,N.all_atoms_ge_one,time_simple N,
    time_inj N (MeasurableEmbedding.id),ae_all_iff.mpr fun i => N.version (A i)]
    with ω ha hu hs hj hc
  have hf (i : ↥D) : (atoms id (N.N ω) ∩ box P T ε M i).Finite := by
    apply finite_atoms hu MeasurableEmbedding.id _ (N.count (A i) ω)
    rw [image_id]
    exact hc i
  intro U hU
  have fin : {q | N.N ω {q} ≠ 0 ∧ Live P U ε M q}.Finite := by
    apply (finite_iUnion hf).subset
    rintro q ⟨hq,i,hb⟩
    exact mem_iUnion.mpr ⟨i,hq,⟨hb.1.1,hb.1.2.trans hU⟩,hb.2⟩
  refine ⟨fin.toFinset,ha,fun _ => fin.mem_toFinset,?_,?_⟩
  · intro q hq
    obtain ⟨hn,i,hb⟩ := fin.mem_toFinset.mp hq
    exact le_antisymm ((measure_mono (singleton_subset_iff.mpr rfl)).trans
      (hs q.1 hb.1.1)) (hu q hn)
  · intro q hq p hp he
    exact hj (fin.mem_toFinset.mp hq).1 (fin.mem_toFinset.mp hp).1
      (congrArg NNReal.toReal he)

theorem kernel_sum {S : Finset Point} (h : Sample P U ε M ν S) (x : Path D)
    (i : ↥D) {u : ℝ≥0} (hu : u ≤ U) :
    (∫ q, kernel P ε M i x u q ∂ν) = ∑ q ∈ S, kernel P ε M i x u q := by
  have hi : IntegrableOn (kernel P ε M i x u) (S : Set Point) ν := by
    rw [← (S : Set Point).biUnion_of_singleton,integrableOn_finite_biUnion S.finite_toSet]
    intro q hq
    refine integrableOn_singleton (by finiteness) ?_
    rw [h.unit q hq]
    simp
  have he : kernel P ε M i x u =ᵐ[ν] (S : Set Point).indicator (kernel P ε M i x u) := by
    filter_upwards [h.support] with q hq
    by_cases hm : q ∈ S
    · exact (indicator_of_mem (show q ∈ (S : Set Point) from hm) _).symm
    rw [indicator_of_notMem (show q ∉ (S : Set Point) from hm)]
    unfold kernel noise
    split
    · next hb => exact (hm ((h.exact_mem q).mpr ⟨hq,i,⟨hb.1.1,hb.1.2.trans hu⟩,hb.2⟩)).elim
    · rfl
  rw [integral_congr_ae he,integral_indicator (S.finite_toSet.measurableSet),setIntegral_finset S hi]
  exact Finset.sum_congr rfl (fun q hq => by simp [Measure.real,h.unit q hq])


/-- Exact compensated sum on any actual configuration of the window.
One exceptional event suffices for every shorter read and terminal atom. -/
theorem coordinate_sum (hε : 0 < ε) (hM : ε < M) (i : ↥D)
    (hpath : ∀ᵐ ω ∂μ, IsCadlag (X ω)) (hstop : IsStoppingTime F τ)
    (hp : MarkedPredictable F (field P 0 T ε M i X))
    (hg : MemLp (field P 0 T ε M i X) 2 (μ.prod (intensity α)))
    (Z : ℝ≥0 → Ω → ℝ) (hc : ∀ᵐ ω ∂μ, IsCadlag (fun u => Z u ω))
    (he : ∀ u, Z u =ᵐ[μ] N.process (hp.stopped hstop) (stopped_memLp hstop hg) u) :
    ∀ᵐ ω ∂μ, ∀ U ≤ T, (U : WithTop ℝ≥0) ≤ τ ω →
      ∀ S, Sample P U ε M (N.N ω) S → ∀ u ≤ U,
        Z u ω = (∑ q ∈ S, kernel P ε M i (X ω) u q) -
          ∫ v in Ioc 0 u, (∫ z in Ioc ε M, z ∂marks α) * amp P i (X ω) v ∂clock := by
  filter_upwards [coordinate_integral hε hM i hpath hstop hp hg Z hc he]
    with ω h U hT hτ S hs u hu
  rw [h U hT hτ u hu,kernel_sum hs _ _ hu]

lemma site_unique {i j : ↥D} {r : ℝ}
    (hi : r ∈ Ico (cell P i) (cell P i + P.l))
    (hj : r ∈ Ico (cell P j) (cell P j + P.l)) : i = j := by
  have step (a b : ↥D) (hab : a.val < b.val) : cell P a + P.l ≤ cell P b := by
    have hn : (a.val:ℝ) + 1 ≤ (b.val:ℝ) := by exact_mod_cast (show a.val + 1 ≤ b.val by omega)
    simpa [cell,add_mul] using mul_le_mul_of_nonneg_right hn P.hl.le
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact (hi.2.not_ge ((step _ _ h).trans hj.1)).elim
  · exact Subtype.ext h
  · exact (hj.2.not_ge ((step _ _ h).trans hi.1)).elim

def actualMark (i : ↥D) (q : Point) (hz : 0 < q.2.2) : Mark D :=
  ⟨q.1,i,q.2.2,hz⟩

lemma kernel_jump {q : Point} {i : ↥D} (hb : q ∈ box P U ε M i) (hε : 0 < ε)
    (a : State D) (ha : pre x q.1 = a) (j : ↥D) :
    a j + kernel P ε M j x q.1 q =
      jump P (actualMark i q (hε.trans hb.2.2.1)) a j := by
  have eq : q.2.1 ∈ Ico (cell P j) (cell P j + P.l) ↔ j = i :=
    ⟨fun h => site_unique h hb.2.1,fun h => h.symm ▸ hb.2.1⟩
  have ht : q.1 ∈ Ioc 0 q.1 := ⟨hb.1.1,le_rfl⟩
  simp only [kernel,noise,ht,eq,hb.2.2,ha,jump,actualMark,true_and,and_true]
  by_cases hj : j = i <;> simp [hj]; ring

def Law (P : Model D) (α : Index) (ε M : ℝ) (U : ℝ≥0) (x : Path D) (C : State D)
    (S : Finset Point) (s : ℝ≥0) : Prop :=
  (∀ i, IntegrableOn (speed P α ε M x i) (Ioc 0 U) clock) ∧
  ∀ u ∈ Icc s U, ∀ i, x u i = curve P α ε M x C u i +
    ∑ q ∈ S, kernel P ε M i x u q

theorem sample_law {S : Finset Point} (h : Sample P U ε M ν S)
    (hx : ∀ i, Balance P α ε M x ν U i) : Law P α ε M U x (x 0) S 0 := by
  refine ⟨fun i => (hx i).1,?_⟩
  intro u hu i
  rw [(hx i).2 u hu.2,kernel_sum h x i hu.2,(clock_pull _ u).1]
  rfl


variable {S : Finset Point} {q : Point} {i : ↥D}

/-- A certificate that the list removes precisely the actual atoms, in
strictly increasing time order. In particular the last time may equal U. -/
inductive Recorded (P : Model D) (ε M : ℝ) (U : ℝ≥0) :
    ℝ≥0 → Finset Point → List (Mark D) → Prop where
  | nil {s : ℝ≥0} (hs : s ≤ U) : Recorded P ε M U s ∅ []
  | cons {s : ℝ≥0} {S : Finset Point} {q : Point} {i : ↥D} {ms : List (Mark D)}
      (hq : q ∈ S) (hb : q ∈ box P U ε M i) (hz : 0 < q.2.2) (hs : s < q.1)
      (ht : ∀ p ∈ S.erase q, q.1 < p.1)
      (tail : Recorded P ε M U q.1 (S.erase q) ms) :
      Recorded P ε M U s S (actualMark i q hz :: ms)

theorem record (hε : 0 < ε) (hs : s ≤ U) (ha : ∀ q ∈ S, Live P U ε M q)
    (hj : InjOn Prod.fst (S : Set Point)) (ht : ∀ q ∈ S, s < q.1) :
    ∃ ms, Recorded P ε M U s S ms := by
  induction S using Finset.strongInductionOn generalizing s with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hne
    · subst S
      exact ⟨[],.nil hs⟩
    obtain ⟨q,hq,hmin⟩ := S.exists_min_image Prod.fst hne
    obtain ⟨i,hb⟩ := ha q hq
    have hl : ∀ p ∈ S.erase q, q.1 < p.1 := by
      intro p hp
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hp
      exact lt_of_le_of_ne (hmin p hm) (fun he => hne (hj hm hq he.symm))
    obtain ⟨ms,hms⟩ := ih _ (Finset.erase_ssubset hq) hb.1.2
      (fun p hp => ha p (Finset.mem_of_mem_erase hp))
      (hj.mono (show (↑(S.erase q) : Set Point) ⊆ S from fun _ hp => Finset.mem_of_mem_erase hp)) hl
    exact ⟨_,.cons hq hb (hε.trans hb.2.2.1) (ht q hq) hl hms⟩

lemma law_quiet (h : Law P α ε M U x C S s) (ht : t ∈ Icc s U)
    (ha : ∀ q ∈ S, t < q.1) : x t = curve P α ε M x C t := by
  funext i
  rw [h.2 t ht i,Finset.sum_eq_zero,add_zero]
  intro q hq
  simp [kernel,noise,(ha q hq).not_ge]

lemma law_tail (h : Law P α ε M U x C S s) (hq : q ∈ S) (hs : s < q.1) :
    Law P α ε M U x (fun i => C i + kernel P ε M i x q.1 q) (S.erase q) q.1 := by
  refine ⟨h.1,?_⟩
  intro u hu i
  have he : kernel P ε M i x u q = kernel P ε M i x q.1 q := by
    simp [kernel,noise,hu.1]
  rw [h.2 u ⟨hs.le.trans hu.1,hu.2⟩ i,← Finset.add_sum_erase _ _ hq,he]
  unfold curve
  ring

lemma law_arc (h : Law P α ε M U x C S s) (hu : q.1 ≤ U)
    (ht : ∀ p ∈ S.erase q, q.1 < p.1) :
    ∀ v ∈ Ico s q.1, x v = curve P α ε M x C v := by
  intro v hv
  apply law_quiet h ⟨hv.1,hv.2.le.trans hu⟩
  intro p hp
  by_cases he : p = q
  · exact he.symm ▸ hv.2
  exact hv.2.trans (ht p (Finset.mem_erase.mpr ⟨he,hp⟩))

theorem law_jump (h : Law P α ε M U x C S s) (hq : q ∈ S) (hs : s < q.1)
    (hb : q ∈ box P U ε M i) (hz : 0 < q.2.2) (hε : 0 < ε)
    (ht : ∀ p ∈ S.erase q, q.1 < p.1) :
    x q.1 = jump P (actualMark i q hz) (curve P α ε M x C q.1) := by
  have he := law_arc h hb.1.2 ht
  have hp := curve_pre (curve_cont h.1 C) he hb.1.2 (u := q.1) ⟨hs,le_rfl⟩
  rw [law_quiet (law_tail h hq hs) ⟨le_rfl,hb.1.2⟩ ht]
  funext j
  rw [← kernel_jump hb hε _ hp j]
  unfold curve
  ring

theorem law_follows {ms : List (Mark D)} (hε : 0 < ε) (hM : ε < M)
    (hr : Recorded P ε M U s S ms) (h : Law P α ε M U x C S s) :
    Follows P (compensation α ε) U (fun r => x r.toNNReal) ms s (x s) := by
  induction hr generalizing C with
  | @nil s hs =>
    have he (v) (hv : v ∈ Icc s U) := law_quiet h hv (by simp)
    have hf := curve_segment h.1 hε hM hs le_rfl
      (fun v hv => he v ⟨hv.1,hv.2.le⟩)
    have ha (r : ℝ) (hr : r ∈ Icc (s:ℝ) U) : x r.toNNReal = curve P α ε M x C r := by
      have hn : (r.toNNReal : ℝ) = r := Real.coe_toNNReal _ (s.val_nonneg.trans hr.1)
      have hv : r.toNNReal ∈ Icc s U := by
        change (s:ℝ) ≤ (r.toNNReal:ℝ) ∧ (r.toNNReal:ℝ) ≤ U
        rw [hn]
        exact hr
      exact (he _ hv).trans (congrArg _ hn)
    rw [Follows]
    refine ⟨hs,by simp,?_⟩
    intro r hri j
    dsimp only
    rw [ha _ hri]
    exact (hf r hri j).congr_of_mem (fun v hv => congrFun (ha v hv) j) hri
  | @cons s S q i ms hq hb hz hs ht tail ih =>
    have he := law_arc h hb.1.2 ht
    have hh := ih (law_tail h hq hs)
    rw [law_jump h hq hs hb hz hε ht] at hh
    rw [Follows]
    refine ⟨hs.le,curve P α ε M x C,(he s ⟨le_rfl,hs⟩).symm,
      curve_segment h.1 hε hM hs.le hb.1.2 he,?_,hh⟩
    intro v hv
    have hn : (v.toNNReal : ℝ) = v := Real.coe_toNNReal _ (s.val_nonneg.trans hv.1)
    have hw : v.toNNReal ∈ Ico s q.1 := by
      change (s:ℝ) ≤ (v.toNNReal:ℝ) ∧ (v.toNNReal:ℝ) < q.1
      rw [hn]
      exact hv
    exact (he _ hw).trans (congrArg _ hn)


end Unified.Theory11
