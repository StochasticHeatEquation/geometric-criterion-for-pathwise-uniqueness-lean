import Unified.Local18.LeftAbsorption

/-! The lower crossing in common-shape-clock-stops. On a surviving
path a positive heat probe stays separated from zero, even when its
infimum need not be attained. The compactness argument is pathwise. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Resolve
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}


theorem heat_state_cont {r : ℝ} (hr : 0 < r) (x : ℝ) :
    Continuous (fun η : FM => evolve η r x) := by
  let f : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun y => heatKernel r (x-y))
    ((continuous_heatKernel hr).comp (continuous_const.sub continuous_id)) (heatKernel r 0)
    (fun y => by rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]; exact heatKernel_le_at_zero hr _)
  apply continuous_iff_continuousAt.mpr
  intro η
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_id (α := FM) (x := 𝓝 η)) f

theorem positive_heat_state {η : FM} (he : η ≠ 0) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    0 < evolve η r x := by
  rw [evolve,integral_pos_iff_support_of_nonneg (fun _ => heatKernel_nonneg _ _)
    (slice_integrable η hr x),show Function.support (fun y : ℝ => heatKernel r (x-y)) = univ by
      ext y; simp [(heatKernel_pos hr _).ne']]
  exact pos_of_ne_zero (Measure.measure_univ_ne_zero.mpr (fun e => he (Subtype.ext e)))

theorem probe_floor {Y : ℝ≥0 → FM} (hy : IsCadlag Y) (sep : MassSeparated Y)
    {T : ℝ≥0} (alive : Y T ≠ 0) {f : FM → ℝ} (hc : Continuous f)
    (pos : ∀ η ≠ 0, 0 < f η) : ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Icc 0 T, c ≤ f (Y s) := by
  refine isCompact_Icc.induction_on
    (p := fun A : Set ℝ≥0 => ∃ c : ℝ, 0 < c ∧ ∀ s ∈ A, c ≤ f (Y s)) ?_ ?_ ?_ ?_
  · exact ⟨1,one_pos,by simp⟩
  · rintro A B sub ⟨c,hc',h⟩
    exact ⟨c,hc',fun s hs => h s (sub hs)⟩
  · rintro A B ⟨c,hc',h⟩ ⟨d,hd,k⟩
    exact ⟨min c d,lt_min hc' hd,fun s hs => hs.elim
      (fun ha => (min_le_left ..).trans (h s ha)) (fun hb => (min_le_right ..).trans (k s hb))⟩
  intro t ht
  have hp : 0 < f (Y t) :=
    pos _ fun e => alive (absorbs_zero sep t (.inl e) T ht.2)
  have hl : 0 < f (Function.leftLim Y t) := by
    rcases ht.1.eq_or_lt with e | e
    · rw [leftLim_eq_of_isBot (show IsBot t by rw [← e]; exact isBot_bot)]
      exact hp
    exact pos _ fun z => alive (absorbs_zero sep t (.inr ⟨e,z⟩) T ht.2)
  obtain ⟨c,hc',h⟩ := exists_between (lt_min hp hl)
  refine ⟨{s | c < f (Y s)},mem_nhdsWithin_of_mem_nhds ?_,c,hc',fun _ hs => hs.le⟩
  rw [← nhdsLT_sup_nhdsGE t]
  exact ⟨((hc.tendsto _).comp (hy.tendsto_nhdsLT_leftLim t)).eventually
      (lt_mem_nhds (lt_min_iff.mp h).2),
    ((hc.tendsto _).comp (continuousWithinAt_Ioi_iff_Ici.mp (hy.isRightContinuous t)).tendsto).eventually
      (lt_mem_nhds (lt_min_iff.mp h).1)⟩

theorem heat_floor_iff {Y : ℝ≥0 → FM} (hy : IsCadlag Y) (sep : MassSeparated Y)
    (T : ℝ≥0) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    Y T ≠ 0 ↔ ∃ c : ℝ, 0 < c ∧ ∀ s ≤ T, c ≤ evolve (Y s) r x := by
  constructor
  · intro alive
    obtain ⟨c,hc,h⟩ := probe_floor hy sep alive (heat_state_cont hr x)
      (fun _ he => positive_heat_state he hr x)
    exact ⟨c,hc,fun s hs => h s ⟨bot_le,hs⟩⟩
  rintro ⟨c,hc,h⟩ e
  have b := hc.trans_le (h T le_rfl)
  simp [e,evolve] at b

/-- The lower cut uses all positive integer levels, indexed from one.
No assumption that the first crossing itself is a low reading. -/
theorem lower_cuts_absorb {Y : ℝ≥0 → FM} (hy : IsCadlag Y) (sep : MassSeparated Y)
    (T : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (low : ∀ n : ℕ, ∃ s ≤ T, evolve (Y s) (a/2) 0 ≤ 1 / ((n:ℝ)+1)) :
    ∀ v ≥ T, Y v = 0 := by
  suffices Y T = 0 from absorbs_zero sep T (.inl this)
  by_contra alive
  obtain ⟨c,hc,b⟩ := (heat_floor_iff hy sep T (half_pos ha) 0).mp alive
  obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hc)).exists
  obtain ⟨s,hs,h⟩ := low n
  exact hn.not_ge ((b s hs).trans h)

variable [F.IsComplete P] [F.IsRightContinuous] {γ : ℝ}
    {W : WhiteNoise P F} {b : Stable.Index} {D : Stable.MarkedPRM b P F}

theorem white_lower_cuts (h : Gaussian.Solution W γ μ X u) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ a : ℝ, 0 < a →
      (∀ n : ℕ, ∃ s ≤ T, evolve (X s ω) (a/2) 0 ≤ 1 / ((n:ℝ)+1)) →
        ∀ v ≥ T, X v ω = 0 := by
  filter_upwards [h.paths.cadlag,white_mass_separated h] with ω hy sep
  exact lower_cuts_absorb hy sep

theorem jump_lower_cuts (h : Stable.LocalSolution D γ μ X u) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ a : ℝ, 0 < a →
      (∀ n : ℕ, ∃ s ≤ T, evolve (X s ω) (a/2) 0 ≤ 1 / ((n:ℝ)+1)) →
        ∀ v ≥ T, X v ω = 0 := by
  filter_upwards [h.paths.cadlag,jump_mass_separated h] with ω hy sep
  exact lower_cuts_absorb hy sep

def lowerCut (Y : ℝ≥0 → FM) (T₀ : ℝ≥0) (a : ℝ) (n : ℕ) : ℝ≥0 :=
  sInf {s | s = T₀ ∨ evolve (Y s) (a/2) 0 ≤ 1 / ((n:ℝ)+1)}

/-- A common bound on the capped lower crossings suffices. In
particular it can be their limit. A cut equal to the cap alone gives
no extinction statement. -/
theorem lower_cut_limit {Y : ℝ≥0 → FM} (hy : IsCadlag Y)
    (cuts : ∀ T : ℝ≥0, ∀ a : ℝ, 0 < a →
      (∀ n : ℕ, ∃ s ≤ T, evolve (Y s) (a/2) 0 ≤ 1 / ((n:ℝ)+1)) →
        ∀ v ≥ T, Y v = 0)
    (T₀ T : ℝ≥0) (hle : T ≤ T₀) (a : ℝ) (ha : 0 < a)
    (hb : ∀ n, lowerCut Y T₀ a n ≤ T) :
    T = T₀ ∨ ∀ v ≥ T, Y v = 0 := by
  rcases hle.eq_or_lt with e | lt
  · exact .inl e
  have after (v : ℝ≥0) (hv : T < v) : Y v = 0 := by
    refine cuts (min v T₀) a ha ?_ v (min_le_left ..)
    intro n
    have h := (hb n).trans_lt (lt_min hv lt)
    rw [lowerCut,csInf_lt_iff (OrderBot.bddBelow _) ⟨T₀,Or.inl rfl⟩] at h
    obtain ⟨s,e,hs⟩ := h
    exact ⟨s,hs.le,Or.resolve_left e (lt_min_iff.mp hs).2.ne⟩
  right
  intro v hv
  rcases hv.eq_or_lt with rfl | h
  · exact tendsto_nhds_unique_of_eventuallyEq (hy.isRightContinuous _) tendsto_const_nhds
      (by filter_upwards [self_mem_nhdsWithin] with r hr using after r hr)
  exact after v h

theorem white_lower_limit (h : Gaussian.Solution W γ μ X u) :
    ∀ᵐ ω ∂P, ∀ T₀ T : ℝ≥0, T ≤ T₀ → ∀ a : ℝ, 0 < a →
      (∀ n, lowerCut (fun s => X s ω) T₀ a n ≤ T) → T = T₀ ∨ ∀ v ≥ T, X v ω = 0 := by
  filter_upwards [h.paths.cadlag,white_lower_cuts h] with ω hy cuts
  exact lower_cut_limit hy cuts

theorem jump_lower_limit (h : Stable.LocalSolution D γ μ X u) :
    ∀ᵐ ω ∂P, ∀ T₀ T : ℝ≥0, T ≤ T₀ → ∀ a : ℝ, 0 < a →
      (∀ n, lowerCut (fun s => X s ω) T₀ a n ≤ T) → T = T₀ ∨ ∀ v ≥ T, X v ω = 0 := by
  filter_upwards [h.paths.cadlag,jump_lower_cuts h] with ω hy cuts
  exact lower_cut_limit hy cuts

end Unified.Local18
