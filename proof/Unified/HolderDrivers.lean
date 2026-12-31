import Unified.HolderDriversMoment

/-! Uniform conditional value and spatial increment estimates.
The constants are chosen before the probability space, initial event and stopping rule. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular
open Shift Clock Mild HeatStart MildKernel

theorem white_cond_estimates {γ : ℝ} {D : ℝ≥0} {H : ℝ}
    (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1) (hD : 0 < D)
    (hH : 0 < H) (hH' : H < min 1 ((3-2)/2)) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
      {W : WhiteNoise P F} {ξ : Ω → FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω},
      WhiteEvolution W γ ξ X u → ∀ {B : Set Ω}, MeasurableSet[F 0] B → P B ≠ 0 →
      ∀ {τ : Ω → WithTop ℝ≥0}, IsStoppingTime F τ → (∀ ω, ω ∉ B → τ ω = 0) →
      ValueBound P[|B] τ ξ X u D 2 2 (2/γ) C ∧
      IncrementBound P[|B] τ ξ X u D 2 2 (2/γ) H C := by
  have hγ : 0 < γ := lt_of_lt_of_le (by norm_num) hg.1
  have hq : 2 ≤ 2/γ := (le_div_iff₀ hγ).mpr (by linarith [hg.2])
  obtain ⟨K,hK,hk⟩ := smooth_mass D (by norm_num : (1:ℝ) ≤ 2) le_rfl
  obtain ⟨L,hL,hl⟩ := delta_mass hD (by norm_num : (1:ℝ) < 2) hH hH'
  refine ⟨whiteConstant (2/γ) (max K L),whiteConstant_finite hq (max_lt hK hL),?_⟩
  intro Ω m P _ F _ _ W ξ X u h B hB hb τ hτ hz
  have hm : MeasurableSet B := F.le 0 _ hB
  constructor
  · intro T hT ε he x
    have ht := lt_add_of_pos_right (T:ℝ) he.1
    obtain ⟨hp,hi,hw⟩ := h.smoothed T ht x
    have hy := hw.mono fun ω hω => sub_eq_of_eq_add' hω
    have hv := white_cond_bound h hm hb hτ hz (good_onTime ht x) hp hi T (c:=1) rfl
      (max_lt hK hL) ((hk T hT ε he x).trans (le_max_left ..)) hy
    simpa only [smoothWeight,div_one,add_sub_cancel_left] using hv
  · intro x z ε hd he
    have ht := lt_add_of_pos_right (D:ℝ) he.1
    obtain ⟨hp,hi,hw⟩ := white_smoothed_sub h D ht x z
    have hy := hw.mono fun ω hω => sub_eq_of_eq_add' hω
    have hv := white_cond_bound h hm hb hτ hz (jump_good_sub (good_onTime ht x) (good_onTime ht z))
      hp hi D (c:=|x-z|^H) rfl (max_lt hK hL)
      ((hl x z ε hd.1 he).trans (le_max_right ..)) hy
    simpa only [deltaWeight,add_sub_cancel_left] using hv

theorem jump_cond_estimates {b : Stable.Index} {γ q H : ℝ} (D : ℝ≥0)
    (hg : 1/b.val ≤ γ ∧ γ < 1) (hq : 1 ≤ q) (hqa : q < b.val) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
      {N : Stable.MarkedPRM b P F} {ξ : Ω → FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω},
      JumpEvolution N γ ξ X u → ∀ {B : Set Ω}, MeasurableSet[F 0] B → P B ≠ 0 →
      ∀ {τ : Ω → WithTop ℝ≥0}, IsStoppingTime F τ → (∀ ω, ω ∉ B → τ ω = 0) →
      ValueBound P[|B] τ ξ X u D b.val (b.val*γ) q C ∧
      IncrementBound P[|B] τ ξ X u D b.val (b.val*γ) q H C := by
  refine ⟨jumpConstant b q,jumpConstant_finite b q,?_⟩
  intro Ω m P _ F _ _ N ξ X u h B hB hb τ hτ hz
  have h : JumpEvolution N γ ξ X u := ⟨hg,h.paths,h.equation⟩
  have hm : MeasurableSet B := F.le 0 _ hB
  constructor
  · intro T _ ε he x
    have ht := lt_add_of_pos_right (T:ℝ) he.1
    obtain ⟨I,hi,hw⟩ := h.smoothed T ht x
    have hy := hw.mono fun ω hω => sub_eq_of_eq_add' hω
    have hv := jump_cond_bound h hm hb hτ hz (good_onTime ht x) hi T (c:=1) hq hqa hy
    simpa only [smoothWeight,div_one,add_sub_cancel_left] using hv
  · intro x z ε _ he
    have ht := lt_add_of_pos_right (D:ℝ) he.1
    obtain ⟨I,hi,hw⟩ := jump_smoothed_sub h D ht x z
    have hy := hw.mono fun ω hω => sub_eq_of_eq_add' hω
    have hv := jump_cond_bound h hm hb hτ hz (jump_good_sub (good_onTime ht x) (good_onTime ht z))
      hi D (c:=|x-z|^H) hq hqa hy
    simpa only [deltaWeight,add_sub_cancel_left] using hv

end Unified.Regular
