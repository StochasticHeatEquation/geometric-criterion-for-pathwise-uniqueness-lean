import Unified.DotTakeover.Group13BackScalar
import Unified.Local18.TraceTail
import Unified.Local18.JumpBackward

/- Transfer deterministic prefix identities to a common event for all
   strict times, then take the left limit at one. The original value of a
   stochastic integral at the terminal time need not be identified. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology TopologicalSpace
open Unified Unified.Stable Unified.Tail Unified.Local17.Backward
open Unified.Local17.ShortRestart Unified.Local16.ClockRoot
open Group13.Absorbing
open SHEClosed.Actual (amplitude amplitude_le)
open SHEClosed.Conditional (Scheme)
open scoped NNReal ENNReal Unified.Conv RealInnerProductSpace
noncomputable section
namespace Group13.Back

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u b : Paths.Field Ω}
    {μ : FiniteMeasure ℝ} {a γ x : ℝ} {r : ℝ≥0}

open Unified.Shift
open Unified.Local18.Backward.Pinned (approach)
variable {N H : ℝ≥0 → Ω → ℝ} {C : ℝ → ℝ≥0∞}

theorem simultaneous (data : Paths.WeakData P F a μ X u)
    (h : Scalar P F X a γ x r C N) :
    ∀ᵐ w ∂P, ∀ s : ℝ≥0, r ≤ s → s < 1 →
      start X x s w - start X x r w = N s w := by
  have h₁ (n : ℕ) : ∀ᵐ w ∂P, r ≤ denseSeq ℝ≥0 n → denseSeq ℝ≥0 n < 1 →
      start X x (denseSeq ℝ≥0 n) w - start X x r w = N (denseSeq ℝ≥0 n) w := by
    by_cases hr : r ≤ denseSeq ℝ≥0 n
    · by_cases ht : denseSeq ℝ≥0 n < 1
      · exact (h.read _ hr ht).mono fun _ hw _ _ => hw
      exact ae_of_all _ fun _ _ hv => (ht hv).elim
    exact ae_of_all _ fun _ hv => (hr hv).elim
  filter_upwards [data.cadlag,ae_all_iff.mpr h₁] with w hw he s hrs hs
  have ht : Tendsto (fun t => start X x t w) (𝓝[>] s) (𝓝 (start X x s w)) :=
    Unified.Local18.Jumps.moving (Y := fun t => X t w) (R := 1) (s := s) x
      (by exact_mod_cast hs) nhdsWithin_le_nhds (hw.isRightContinuous s)
  have hn : Tendsto (fun t => N t w) (𝓝[>] s) (𝓝 (N s w)) :=
    (h.cadlag w).isRightContinuous s
  apply sub_eq_zero.mp
  by_contra hne
  have ho : {(0 : ℝ)}ᶜ ∈ 𝓝 (start X x s w - start X x r w - N s w) :=
    isClosed_singleton.isOpen_compl.mem_nhds hne
  have bad : ∀ᶠ t in 𝓝[>] s, start X x t w - start X x r w - N t w ≠ 0 :=
    ((ht.sub_const (start X x r w)).sub hn).eventually ho
  obtain ⟨t,ht',he'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp bad
  obtain ⟨_,⟨n,rfl⟩,h₀,h₂⟩ := (denseRange_denseSeq ℝ≥0).exists_between (lt_min ht' hs)
  exact he' ⟨h₀,(lt_min_iff.mp h₂).1⟩
    (sub_eq_zero.mpr (he n (hrs.trans h₀.le) (lt_min_iff.mp h₂).2))

def freeze (f : ℝ≥0 → ℝ) (t : ℝ≥0) :=
  if t < 1 then f t else Function.leftLim f 1

theorem freeze_left {f : ℝ≥0 → ℝ} (h : IsCadlag f) :
    Tendsto (freeze f) (𝓝[<] (1:ℝ≥0)) (𝓝 (freeze f 1)) := by
  rw [show freeze f 1 = Function.leftLim f 1 from if_neg (lt_irrefl _)]
  apply (h.tendsto_nhdsLT_leftLim 1).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [freeze,ite_eq_left (show t < 1 from ht)]

theorem freeze_cadlag {f : ℝ≥0 → ℝ} (h : IsCadlag f) : IsCadlag (freeze f) := by
  constructor
  · intro s
    change Tendsto (freeze f) (𝓝[>] s) (𝓝 (freeze f s))
    by_cases hs : s < 1
    · rw [show freeze f s = f s from if_pos hs]
      have ht : Tendsto f (𝓝[>] s) (𝓝 (f s)) := h.isRightContinuous s
      apply ht.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)] with t ht'
      simp only [freeze,ite_eq_left (show t < 1 from ht')]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htt := (le_of_not_gt hs).trans (le_of_lt (show s < t from ht))
    simp only [freeze,ite_eq_right hs,ite_eq_right htt.not_gt]
  intro s
  rcases le_or_gt s 1 with hs|hs
  · refine ⟨_,(h.tendsto_nhdsLT_leftLim s).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [freeze,ite_eq_left ((show t < s from ht).trans_le hs)]
  refine ⟨Function.leftLim f 1,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs)] with t ht
  simp only [freeze,ite_eq_right (not_lt.mpr (show 1 < t from ht).le)]

def extension (μ : FiniteMeasure ℝ) (x : ℝ) (N : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (w : Ω) :=
  max 0 (HeatStart.evolve μ 1 x + freeze (fun t => N t w) s)

structure Version (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω)
    (μ : FiniteMeasure ℝ) (x : ℝ) (H : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : Adapted F H
  cadlag : ∀ w, IsCadlag (fun t => H t w)
  positive : ∀ t, ∀ w, 0 ≤ H t w
  stopped : ∀ t, 1 ≤ t → H t = H 1
  left : ∀ w, Tendsto (fun s => H s w) (𝓝[<] (1:ℝ≥0)) (𝓝 (H 1 w))
  initial : H 0 =ᵐ[P] fun _ => HeatStart.evolve μ 1 x
  agrees : ∀ᵐ w ∂P, ∀ t < (1:ℝ≥0), H t w = start X x t w

theorem make_version (data : Paths.WeakData P F a μ X u)
    (h : Scalar P F X a γ x 0 C N) :
    Version P F X μ x (extension μ x N) := by
  let g := fun z : ℝ => max 0 (HeatStart.evolve μ 1 x + z)
  have hg : Continuous g := by unfold g; fun_prop
  refine ⟨?_,fun w => (freeze_cadlag (h.cadlag w)).continuous_comp hg,
    fun _ _ => le_max_left ..,?_,fun w => (hg.tendsto _).comp (freeze_left (h.cadlag w)),?_,?_⟩
  · intro t
    refine hg.measurable.comp (show Measurable[F t] (fun w => freeze (fun s => N s w) t) from ?_)
    by_cases ht : t < 1
    · simpa only [freeze,ite_eq_left ht] using h.adapted t
    obtain ⟨s,hs,hl⟩ := approach (T := (1:ℝ≥0)) zero_lt_one
    have hm (n : ℕ) : Measurable[F t] (N (s n)) :=
      (h.adapted _).mono (F.mono ((hs n).le.trans (le_of_not_gt ht))) le_rfl
    have htend : Tendsto (fun n => N (s n)) atTop (𝓝 (fun w => freeze (fun z => N z w) t)) := by
      apply tendsto_pi_nhds.mpr
      intro w
      simpa only [freeze,ite_eq_right ht,Function.comp_def] using
        ((h.cadlag w).tendsto_nhdsLT_leftLim 1).comp hl
    letI : MeasurableSpace Ω := F t
    exact measurable_of_tendsto_metrizable hm htend
  · intro t ht
    funext w
    simp [extension,freeze,ht.not_gt]
  · filter_upwards [h.zero] with w hw
    simp [extension,freeze,hw 0 le_rfl,max_eq_right (HeatStart.nonneg μ 1 x)]
  filter_upwards [data.initial,simultaneous data h] with w hw he t ht
  have hz : start X x 0 w = HeatStart.evolve μ 1 x := by simp [start,hw]
  have hx := he t bot_le ht
  rw [hz] at hx
  rw [extension,freeze,ite_eq_left ht,← hx,show HeatStart.evolve μ 1 x +
    (start X x t w - HeatStart.evolve μ 1 x) = start X x t w by abel]
  exact max_eq_right (HeatStart.nonneg _ _ _)

theorem max_dom (data : Paths.WeakData P F a μ X u) (v : Version P F X μ x H)
    (h : Scalar P F X a γ x r C N) (hr : r < 1) :
    maximum r 1 H ≤ᵐ[P] maximum r 1 N := by
  filter_upwards [v.agrees,simultaneous data h,h.zero] with w hw he hz
  have ht (s : ℝ≥0) (hrs : r ≤ s) (hs : s < 1) :
      ‖H s w - H r w‖ₑ ≤ maximum r 1 N w := by
    rw [hw _ hs,hw _ hr,he s hrs hs]
    exact le_iSup₂_of_le (s:ℝ) ⟨NNReal.coe_le_coe.mpr hrs,NNReal.coe_le_coe.mpr hs.le⟩
      (by simp only [Real.toNNReal_coe,hz r le_rfl,sub_zero,le_refl])
  refine iSup₂_le fun s hs => ?_
  have h₁ : r ≤ s.toNNReal := by simpa using Real.toNNReal_mono hs.1
  have h₂ : s.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr hs.2
  change ‖H s.toNNReal w - H r w‖ₑ ≤ maximum r 1 N w
  rcases h₂.eq_or_lt with h₂|h₂
  · rw [h₂,Real.eNorm_eq_ofReal_abs]
    obtain ⟨t,_,hl⟩ := approach (T := (1:ℝ≥0)) zero_lt_one
    refine le_of_tendsto (ENNReal.tendsto_ofReal (((v.left w).comp hl).sub_const (H r w)).abs) ?_
    filter_upwards [hl.eventually self_mem_nhdsWithin,
      (hl.mono_right nhdsWithin_le_nhds).eventually (lt_mem_nhds hr)] with n hn hn'
    simpa only [Function.comp_apply,Real.eNorm_eq_ofReal_abs] using
      ht (t n) (show r < t n from hn').le hn
  exact ht _ h₁ h₂

def AtCut (P : Measure Ω) (F : Filtration ℝ≥0 m) (H : ℝ≥0 → Ω → ℝ)
    (γ q : ℝ) (K : ℝ≥0∞) (r : ℝ≥0) :=
  P⁻[fun w => maximum r 1 H w ^ q | F r] ≤ᵐ[P]
    fun w => K * (1 + ‖H r w‖ₑ ^ (q*γ))

variable [IsProbabilityMeasure P]

theorem transfer (data : Paths.WeakData P F a μ X u) (v : Version P F X μ x H)
    (h : Scalar P F X a γ x r C N) (hr : r < 1) {q : ℝ} (hq : 1 ≤ q) (hqa : q < a) :
    AtCut P F H γ q (cost a γ C q) r := by
  have he : (fun w => maximum r 1 H w ^ q) ≤ᵐ[P] (fun w => maximum r 1 N w ^ q) :=
    (max_dom data v h hr).mono fun _ hw => ENNReal.rpow_le_rpow hw (zero_le_one.trans hq)
  unfold AtCut
  filter_upwards [condLExp_mono (mΩ := F r) he,h.bound q hq hqa,v.agrees] with w hw hb hh
  rw [hh _ hr]
  exact hw.trans hb

end Group13.Back
#check Group13.Back.make_version
#check Group13.Back.transfer
#print axioms Group13.Back.make_version
#print axioms Group13.Back.transfer
