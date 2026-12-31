import Unified.RenewWalshTerminal

open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    {H : ℝ≥0 → Ω → ℝ → ℝ}

namespace Transport
open Unified.Gaussian Unified.Gaussian.TailWalsh

def residual (τ : Ω → ℝ≥0) (σ : Ω → WithTop ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  (σ ω).map (fun s => s - τ ω)

variable {σ : Ω → WithTop ℝ≥0}
theorem residual_stop (hσ : IsStoppingTime F σ) :
    IsStoppingTime (filtration hτ) (residual τ σ) := by
  intro t
  have he : {ω | residual τ σ ω ≤ ↑t} =
      {ω | σ ω ≤ (↑(τ ω+t) : WithTop ℝ≥0)} := by
    ext ω
    simp only [mem_ofPred_eq,residual]
    cases σ ω with
    | top => exact iff_of_false (not_le.mpr (WithTop.coe_lt_top t)) (not_le.mpr (WithTop.coe_lt_top _))
    | coe s =>
      change (↑(s-τ ω) : WithTop ℝ≥0) ≤ ↑t ↔ (↑s : WithTop ℝ≥0) ≤ ↑(τ ω+t)
      rw [WithTop.coe_le_coe,WithTop.coe_le_coe,tsub_le_iff_right,add_comm]
  rw [he]
  exact hσ.measurableSet_stopping_time_le (stopping hτ t)

omit m in
theorem residual_pos {ω : Ω} {s : ℝ≥0} (hs : 0 < s) :
    (↑s : WithTop ℝ≥0) ≤ residual τ σ ω ↔ (↑(τ ω+s) : WithTop ℝ≥0) ≤ σ ω := by
  unfold residual
  cases σ ω with
  | top => exact iff_of_true le_top le_top
  | coe t =>
    change (↑s : WithTop ℝ≥0) ≤ ↑(t-τ ω) ↔ (↑(τ ω+s) : WithTop ℝ≥0) ≤ ↑t
    rw [WithTop.coe_le_coe,WithTop.coe_le_coe]
    by_cases h : τ ω ≤ t
    · simp [le_tsub_iff_right h,add_comm]
    · have hh : ¬ τ ω + s ≤ t := fun he => h (le_self_add.trans he)
      simp [tsub_eq_zero_of_le (le_of_not_ge h),hh,hs.not_ge]

omit m in
theorem shifted_stop (τ : Ω → ℝ≥0) (σ : Ω → WithTop ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) :
    zeroExtendField (stopField (residual τ σ) (shiftH τ H)) =
      zeroExtendField (after τ (stopField σ H)) ∘ forward τ := by
  funext p
  rcases lt_or_ge 0 p.1 with hp|hp
  · have hx := Real.toNNReal_pos.mpr hp
    have hu : 0 < τ p.2.1 + p.1.toNNReal := lt_of_lt_of_le hx le_add_self
    simp only [Function.comp_apply,forward,zeroExtendField,stopField,after,shiftH]
    simp only [hp.le,add_nonneg hp.le (τ p.2.1).coe_nonneg,ite_true,Real.toNNReal_add hp.le
      (τ p.2.1).coe_nonneg,Real.toNNReal_coe,add_comm p.1.toNNReal,lt_add_of_pos_right (τ p.2.1) hx,
      hx,hu,residual_pos (τ:=τ) (σ:=σ) (ω:=p.2.1) hx,true_and]
  · have he : (p.1 + (τ p.2.1:ℝ)).toNNReal ≤ τ p.2.1 :=
      Real.toNNReal_le_iff_le_coe.mpr (add_le_of_nonpos_left hp)
    simp [zeroExtendField,forward,after,stopField,Real.toNNReal_of_nonpos hp,he.not_gt]

include hτ in
theorem shifted_mem (hσ : IsStoppingTime F σ)
    (hf : MemLp (zeroExtendField (stopField σ H)) 2 (μ P)) :
    MemLp (zeroExtendField (stopField (residual τ σ) (shiftH τ H))) 2 (μ P) := by
  rw [shifted_stop]
  have he : stopField σ (after τ H) = after τ (stopField σ H) := by
    funext t ω y
    simp only [stopField,after];split_ifs <;> rfl
  rw [← he]
  exact (after_mem hτ hσ hf).comp_measurePreserving (forward_pres hτ P)

omit m in
theorem shifted_window (τ : Ω → ℝ≥0) (σ : Ω → WithTop ℝ≥0)
    (H : ℝ≥0 → Ω → ℝ → ℝ) (t : ℝ≥0) :
    zeroExtendField (timeWindow 0 t (stopField (residual τ σ) (shiftH τ H))) ∘ back τ =
    zeroExtendField (clipped τ (fun ω => τ ω+t) (stopField σ H)) := by
  have hu : τ ≤ fun ω => τ ω + t := fun _ => le_self_add
  funext p
  simp only [Function.comp_apply,back,zeroExtendField,timeWindow,clipped_eval hu,mem_Ioc]
  rcases lt_or_ge (τ p.2.1 : ℝ) p.1 with hp|hp
  · have hs := sub_pos.mpr hp
    have hx := Real.toNNReal_pos.mpr hs
    have ha : τ p.2.1 + (p.1 - τ p.2.1).toNNReal = p.1.toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_add,Real.coe_toNNReal _ hs.le,
        Real.coe_toNNReal _ ((τ _).coe_nonneg.trans hp.le),add_sub_cancel]
    have hq : τ p.2.1 < p.1.toNNReal := Real.lt_toNNReal_iff_coe_lt.mpr hp
    have hb : (p.1 - τ p.2.1).toNNReal ≤ t ↔ p.1.toNNReal ≤ τ p.2.1+t := by
      rw [← ha,add_le_add_iff_left]
    simp only [hs.le,(τ _).coe_nonneg.trans hp.le,hq,hx,hb,stopField,shiftH,
      residual_pos (τ:=τ) (σ:=σ) (ω:=p.2.1) hx,ite_true,true_and,ha,lt_of_le_of_lt (show 0 ≤ τ p.2.1 from bot_le) hq]
  · have hq := Real.toNNReal_le_iff_le_coe.mpr hp
    simp [Real.toNNReal_of_nonpos (sub_nonpos.mpr hp),hq.not_gt]

end Transport
end Unified.Shift
