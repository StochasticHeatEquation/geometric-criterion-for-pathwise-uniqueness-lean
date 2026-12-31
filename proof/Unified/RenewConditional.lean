import Unified.RenewSize
import Unified.RenewPanel
import Unified.RenewFull

/-! A sufficient estimate for a prescribed positive delay. All quantitative
inputs here are at deterministic times, localized by the earlier mass.
The estimate itself is separate from the stopping and integration lemmas. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Paths
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {X : Paths.Process Ω} {u : Paths.Field Ω} {α : ℝ}
    {ξ : Ω → FiniteMeasure ℝ} {t : ℝ≥0}

def ConditionalHolder (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (X : Paths.Process Ω) (t : ℝ≥0) : Prop :=
  ∀ L n : ℕ, ∃ (ζ : ℝ) (C : ℝ≥0), 0 < ζ ∧
    ∀ (s : ℝ≥0) (B : Set Ω), MeasurableSet[F s] B →
      (∀ ω ∈ B, (X s ω).mass ≤ (L : ℝ≥0)) →
      (∫⁻ ω in B, holderSize n ζ (recoveredProfile (X (s+t) ω)) ∂P) ≤ C * P B

private theorem markov {C ε : ℝ≥0} (h : 0 < ε) :
    ∃ b : ℝ≥0, ∀ (Y : Ω → ℝ≥0∞) (B : Set Ω), Measurable Y → MeasurableSet B →
      (∫⁻ ω in B, Y ω ∂P) ≤ C * P B →
        P (B ∩ {ω | ¬ Y ω ≤ b}) ≤ ε * P B := by
  let b := C / ε + 1
  have hb : (b:ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (by unfold b; positivity)
  have hc : (C:ℝ≥0∞) ≤ b * (ε:ℝ≥0∞) := by
    rw [← ENNReal.coe_mul,ENNReal.coe_le_coe,← div_le_iff₀ h]
    exact le_self_add
  refine ⟨b,fun Y B hm hB hY => ?_⟩
  apply (ENNReal.mul_le_mul_iff_right hb ENNReal.coe_ne_top).mp
  have hm' := hB.inter (measurableSet_le hm (measurable_const (a := (b:ℝ≥0∞)))).compl
  rw [← setLIntegral_const,← mul_assoc]
  refine le_trans ?_ (hY.trans (mul_le_mul' hc le_rfl))
  refine le_trans ?_ (lintegral_mono_set (inter_subset_left (t:={ω | ¬ Y ω ≤ b})))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hm'] with ω hw
  exact (lt_of_not_ge hw.2).le

theorem conditionalCompact_of_holder (ha : Adapted F X) (hf : Fixed X P) (ht : 0 < t)
    (hc : ConditionalHolder P F X t) : ConditionalCompact P F X t := by
  intro L ε hε
  obtain ⟨δ,hδ,hsum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  choose ζ C hζ he using hc L
  choose b hb using fun n => markov (P := P) (C := C n) (hδ n)
  refine ⟨_,compact_control_set b hζ,?_⟩
  intro s B hB hL
  let V (ω : Ω) := recoveredProfile (X (s+t) ω)
  have hv : Measurable V := measurable_recover.comp ((ha (s+t)).mono (F.le _) le_rfl)
  let A (n : ℕ) := B ∩ {ω | ¬ holderSize n (ζ n) (V ω) ≤ b n}
  have hi (n : ℕ) : P (A n) ≤ δ n * P B := hb n _ B
    ((measurable_holderSize n (ζ n)).comp hv) (F.le _ _ hB) (he n s B hB hL)
  obtain ⟨v,_,hreg⟩ := hf (s+t) (add_pos_of_nonneg_of_pos bot_le ht)
  refine le_trans (measure_mono_ae ?_) ((measure_iUnion_le A).trans
    ((tsum_le_tsum hi).trans ?_))
  · filter_upwards [hreg] with ω hw
    rintro ⟨hwB,hn⟩
    by_contra hbad
    apply hn
    refine ⟨V ω,fun n => (holderSize_le (hζ n) _ _).mp ?_,recover_spec ⟨v ω,hw⟩⟩
    exact of_not_not fun hh => hbad (mem_iUnion.mpr ⟨n,hwB,hh⟩)
  · rw [ENNReal.tsum_mul_right]
    exact mul_le_mul' hsum.le le_rfl

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : SheTheorem.WhiteNoise P F} {γ : ℝ} {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))

include hτ in
omit [F.IsRightContinuous] in
theorem RandomPaths.grid_of_holder (h : RandomPaths P F α ξ X u) (hf : Fixed X P)
    (ht : 0 < t) (hc : ConditionalHolder P F X t) : GridContainment P X τ t :=
  h.grid_conditional hτ (conditionalCompact_of_holder h.adapted hf ht hc)

theorem WhiteStart.restart_of_holder (h : WhiteStart W γ ξ X u)
    (hc : ∀ t, 0 < t → ConditionalHolder P F X t) :
    WhiteStart (randomWhite W hτ) γ (state τ X) (path τ X) (density τ u) :=
  h.1.restart_grid hτ fun t ht => h.1.paths.grid_of_holder hτ h.2 ht (hc t ht)

theorem JumpStart.restart_of_holder (h : JumpStart D γ ξ X u)
    (hc : ∀ t, 0 < t → ConditionalHolder P F X t) :
    JumpStart (randomPRM D hτ) γ (state τ X) (path τ X) (density τ u) :=
  h.1.restart_grid hτ fun t ht => h.1.paths.grid_of_holder hτ h.2 ht (hc t ht)
end Unified.Shift
