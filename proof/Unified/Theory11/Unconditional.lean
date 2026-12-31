import Unified.Theory11.StoppedLayer

noncomputable section
open Set Filter MeasureTheory TopologicalSpace Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D} {ε M : ℝ} {s t T : ℝ≥0}
    {ms : List (Mark D)} {S : Finset Point} {ν : Measure Point}

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F} {X : Ω → Path D}
    {x : Path D} {a : Ω → State D} {A : State D × ℝ → State D}

open Unified.Shift
variable {τ : Ω → ℝ≥0} {g : Ω × Point → ℝ}
  (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))

variable {Y : Ω → Path D}

def relative (τ : Ω → ℝ≥0) (Y : Ω → Path D) (ω : Ω) (u : ℝ≥0) := Y ω (τ ω + u)

/-- Evaluate an adapted càdlàg vector at a finite stop, without imposing
a deterministic upper bound on that stop. -/
lemma sample_vector {r : Ω → ℝ≥0}
    (hr : IsStoppingTime F (fun ω => (r ω : WithTop ℝ≥0)))
    (ha : Adapted F (fun u ω => Y ω u)) (hc : ∀ ω, IsCadlag (Y ω)) :
    Measurable[hr.measurableSpace] (fun ω => Y ω (r ω)) := by
  have hm := halt_adapted ha hc hr
  intro B hB
  let E := {ω | Y ω (r ω) ∈ B}
  have he (u : ℝ≥0) : MeasurableSet[F u] (E ∩ {ω | (r ω : WithTop ℝ≥0) ≤ ↑u}) := by
    convert (hm u hB).inter (hr u) using 1
    ext ω
    by_cases h : r ω ≤ u
    · change (Y ω (r ω) ∈ B ∧ (r ω : WithTop ℝ≥0) ≤ ↑u) ↔
        Y ω (min (r ω) u) ∈ B ∧ (r ω : WithTop ℝ≥0) ≤ ↑u
      rw [min_eq_left h]
    · change (Y ω (r ω) ∈ B ∧ (r ω : WithTop ℝ≥0) ≤ ↑u) ↔
        Y ω (min (r ω) u) ∈ B ∧ (r ω : WithTop ℝ≥0) ≤ ↑u
      exact ⟨fun hp => (h (WithTop.coe_le_coe.mp hp.2)).elim,
        fun hp => (h (WithTop.coe_le_coe.mp hp.2)).elim⟩
  refine (hr.measurableSet E).mpr ⟨?_,he⟩
  have eq : E = ⋃ n : ℕ, E ∩ {ω | (r ω : WithTop ℝ≥0) ≤ ↑(n:ℝ≥0)} := by
    ext ω
    simp only [mem_iUnion,mem_inter_iff,mem_ofPred_eq,WithTop.coe_le_coe]
    exact ⟨fun h => (exists_nat_ge (r ω)).imp fun _ hn => ⟨h,hn⟩,fun ⟨_,h,_⟩ => h⟩
  rw [eq]
  exact MeasurableSet.iUnion fun n => (le_iSup (fun r => F r) (n:ℝ≥0)) _ (he n)

/-- Generalized from the finite-measure path shift in RenewPaths. -/
lemma translate_cadlag {E : Type*} [TopologicalSpace E] {f : ℝ≥0 → E}
    (hc : IsCadlag f) (r : ℝ≥0) : IsCadlag (fun t => f (r+t)) := by
  constructor
  · intro t
    refine (hc.isRightContinuous (r+t)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_const.add continuous_id).continuousAt.continuousWithinAt,?_⟩)
    filter_upwards [self_mem_nhdsWithin] with s hs using add_lt_add_right (show t < s from hs) r
  · intro t
    obtain ⟨l,hl⟩ := hc.tendsto_nhdsLT (r+t)
    refine ⟨l,hl.comp (tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_const.add continuous_id).continuousAt.continuousWithinAt,?_⟩)⟩
    filter_upwards [self_mem_nhdsWithin] with s hs using add_lt_add_right (show s < t from hs) r

omit m in
lemma relative_pre {ω : Ω} (h : IsCadlag (Y ω)) (τ : Ω → ℝ≥0) (hs : 0 < s) :
    pre (relative τ Y ω) s = pre (Y ω) (τ ω+s) := by
  have : NeBot (𝓝[<] s) := nhdsLT_neBot_of_exists_lt ⟨_,hs⟩
  apply leftLim_eq_of_tendsto
  refine (h.tendsto_nhdsLT_leftLim _).comp (tendsto_nhdsWithin_iff.mpr
    ⟨(continuous_const.add continuous_id).continuousAt.continuousWithinAt,?_⟩)
  filter_upwards [self_mem_nhdsWithin] with v hv using add_lt_add_right (show v < s from hv) _

omit m in
lemma relative_field (hc : ∀ ω, IsCadlag (Y ω)) (P : Model D) (τ : Ω → ℝ≥0) (T : ℝ≥0)
    (M : ℝ) (i : ↥D) :
    shifted τ (futureField P τ T M i Y) = field P 0 T 0 M i (relative τ Y) := by
  funext z
  rcases eq_or_ne z.2.1 0 with he|he
  · simp [shifted,translate,futureField,noise,field,he]
  · simp [shifted,translate,futureField,noise,field,relative_pre (hc z.1) τ (pos_of_ne_zero he)]

variable [F.IsComplete μ] [F.IsRightContinuous]

theorem after_window (h : After P N τ T M a Y) :
    OnWindow P (randomPRM N hτ) T M a (relative τ Y) := by
  refine ⟨⟨fun u => sample_vector (stopping hτ u) h.adapted h.paths,
    fun ω => translate_cadlag (h.paths ω) (τ ω),fun ω => by simp [relative,h.start]⟩,?_⟩
  intro i
  obtain ⟨I,hi,_,hc,he⟩ := h.equation i
  have hf := compensated_shift (E := randomPRM N hτ) hτ hi (fun _ => rfl)
  rw [relative_field h.paths] at hf
  refine ⟨_,hf,fun ω => (translate_cadlag (hc ω) (τ ω)).sub IsCadlag.const,?_⟩
  filter_upwards [he] with ω hw u hu
  have hh := (hw (τ ω+u) ⟨le_self_add,add_le_add_right hu _⟩).2
  have hm : MeasurableEmbedding (fun v : ℝ≥0 => τ ω + v) :=
    Continuous.measurableEmbedding (by fun_prop) (fun _ _ h => add_left_cancel h)
  rw [← map_clock,hm.integral_map] at hh
  unfold relative
  linarith


/-- The cover previously required by restart_unique is intrinsic to the
original compensated equation. No integrability of the start is needed. -/
theorem restart_unique_after {L : Scheme P α M T} {H : History L (randomPRM N hτ)}
    (hx : LocalStrong H a X) (hy : After P N τ T M a Y) :
    ∀ᵐ ω ∂μ, EqOn (original τ X ω) (Y ω) (Icc (τ ω) (τ ω+T)) := by
  obtain ⟨σ,W,hl,hi,hw⟩ := window_cover (after_window hτ hy) ((L.q.pos 0).trans (L.q.lt 0))
  refine restart_unique hτ hx σ W hl (fun k => ae_of_all _ (hi k)) ?_
  filter_upwards with ω
  obtain ⟨k,hk,hs,he⟩ := hw ω
  exact ⟨k,hk,hs,fun u hu => he (mem_Iic.mpr hu)⟩

omit [F.IsComplete μ] [F.IsRightContinuous] in
theorem after_initial (h : After P N τ T M a Y) : Measurable[hτ.measurableSpace] a := by
  rw [← funext h.start]
  exact sample_vector hτ h.adapted h.paths

include hτ

/-- Every solution has the same causal realization on the actual future noise. -/
theorem after_reader (L : Scheme P α M T) (h : After P N τ T M a Y) :
    ∀ᵐ ω ∂μ, ∀ u ≤ T,
      Y ω (τ ω+u) = capMap L (a ω,shiftedMeasure N (τ ω) ω) u := by
  obtain ⟨H,hs⟩ := restart_family hτ L N
  obtain ⟨V,hv,_,_,_,he⟩ := hs a (after_initial hτ h)
  filter_upwards [he,restart_unique_after hτ hv h] with ω hw hu u ht
  exact (hu (show τ ω+u ∈ Icc (τ ω) (τ ω+T) from ⟨le_self_add,add_le_add_right ht _⟩)).symm.trans
    (hw u ht).symm

/-- Pathwise uniqueness on the original random window, for arbitrary
solutions and arbitrary finite initial vectors. -/
theorem after_unique (hM : 0 < M) (hx : After P N τ T M a X) (hy : After P N τ T M a Y) :
    ∀ᵐ ω ∂μ, EqOn (X ω) (Y ω) (Icc (τ ω) (τ ω+T)) := by
  obtain ⟨L⟩ := scheme_exists P α hM T
  filter_upwards [after_reader hτ L hx,after_reader hτ L hy] with ω hu hv t ht
  have hs : t - τ ω ≤ T := tsub_le_iff_right.mpr (ht.2.trans_eq (add_comm _ _))
  simpa only [add_tsub_cancel_of_le ht.1] using (hu _ hs).trans (hv _ hs).symm

theorem after_order {b : Ω → State D} (hM : 0 < M)
    (hx : After P N τ T M a X) (hy : After P N τ T M b Y) :
    ∀ᵐ ω ∂μ, a ω ≤ b ω → ∀ t ∈ Icc (τ ω) (τ ω+T),
      X ω t ≤ Y ω t ∧ (0 ≤ a ω → 0 ≤ X ω t) := by
  obtain ⟨L⟩ := scheme_exists P α hM T
  have ha : Measurable[filtration hτ 0] a := by rw [Shift.zero]; exact after_initial hτ hx
  have hb : Measurable[filtration hτ 0] b := by rw [Shift.zero]; exact after_initial hτ hy
  filter_upwards [after_reader hτ L hx,after_reader hτ L hy,
    capMap_order L (randomPRM N hτ) ha hb] with ω hu hv ho hab t ht
  have hs : t - τ ω ≤ T := tsub_le_iff_right.mpr (ht.2.trans_eq (add_comm _ _))
  have h := ho hab (t - τ ω)
  change capMap L (a ω,shiftedMeasure N (τ ω) ω) (t-τ ω) ≤
    capMap L (b ω,shiftedMeasure N (τ ω) ω) (t-τ ω) ∧
      (0 ≤ a ω → 0 ≤ capMap L (a ω,shiftedMeasure N (τ ω) ω) (t-τ ω)) at h
  rwa [← hu _ hs,← hv _ hs,add_tsub_cancel_of_le ht.1] at h


end Unified.Theory11
