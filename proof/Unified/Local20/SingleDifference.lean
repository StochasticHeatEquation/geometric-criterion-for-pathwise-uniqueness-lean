import Unified.Local20.SingleData

/-! Stability on a single probability space, including arbitrary choices of
predictable representatives and compensated-integral versions. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Single
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

open Cap (view)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {S : Set ℝ} {M : ℝ}

variable {η : ℝ≥0} {B R δ : ℝ} {b : Ω → Field} {H V : ℝ≥0 → Ω → ℝ → ℝ}
    {κ : Type*} {d : HilbertBasis κ ℝ Conv.Space}
    {L N : ℝ≥0 → Ω → Conv.Space}
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ Hilbert)

variable {c : ℝ≥0 → Ω → ℝ → ℝ} {W : Ω → Conv.Space}

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem energy_meas (η : ℝ) (p : PredictableField F H) :
    Measurable (fun ω => ∫⁻ y, ‖w η y * view H ω y‖ₑ ^ 2 ∂slab) :=
  (((w_meas η).comp measurable_snd |>.mul
    (show Tail.Pred F H from p).meas).eNorm.pow_const (2:ℕ)).lintegral_prod_right'

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem energy_sub {ρ : ℝ} (p : PredictableField F H)
    (hf : energy P ρ H ≠ ∞) (hv : energy P ρ V ≠ ∞) :
    energy P ρ (H-V) ≠ ∞ := by
  refine ne_top_of_le_ne_top (show 2 * energy P ρ H + 2 * energy P ρ V ≠ ∞ by finiteness) ?_
  unfold energy
  rw [← lintegral_const_mul' _ _ (by finiteness),← lintegral_const_mul' _ _ (by finiteness),
    ← lintegral_add_left (show Measurable (fun ω => 2 * ∫⁻ y, ‖w ρ y * view H ω y‖ₑ ^ 2 ∂slab)
      from measurable_const.mul (energy_meas ρ p))]
  apply lintegral_mono
  intro ω
  dsimp only
  rw [← lintegral_const_mul' _ _ (by finiteness),← lintegral_const_mul' _ _ (by finiteness),
    ← lintegral_add_left (show Measurable (fun y => 2 * ‖w ρ y * view H ω y‖ₑ ^ 2) from
      measurable_const.mul (((w_meas ρ).mul (density_meas p ω)).eNorm.pow_const (2:ℕ)))]
  apply lintegral_mono
  intro y
  change ‖w ρ y * (view H ω y - view V ω y)‖ₑ ^ 2 ≤ _
  rw [mul_sub]
  exact sub_sq _ _

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem zero_ae {ρ : ℝ} (p : PredictableField F H) (hz : energy P ρ H = 0) :
    ∀ᵐ ω ∂P, view H ω =ᵐ[slab] 0 := by
  filter_upwards [(lintegral_eq_zero_iff (energy_meas ρ p)).mp hz] with ω hw
  filter_upwards [(lintegral_eq_zero_iff
    (((w_meas ρ).mul (density_meas p ω)).eNorm.pow_const (2:ℕ))).mp hw] with y hy
  simpa [(w_pos ρ y).ne'] using hy

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem difference {ρ : ℝ} {X Y : Ω → Hilbert} (hx : Represents P ρ X H)
    (hy : Represents P ρ Y V) : cost P (X-Y) = energy P ρ (H-V) := by
  apply lintegral_congr_ae
  filter_upwards [hx,hy] with ω h k
  rw [Pi.sub_apply,Lp.eNorm_def,sq_norm (Lp.aestronglyMeasurable _)]
  apply lintegral_congr_ae
  filter_upwards [h,k,Lp.coeFn_sub (X ω) (Y ω)] with z he hk hl
  rw [hl,Pi.sub_apply,he,hk]
  exact congrArg (fun x : ℝ => ‖x‖ₑ ^ 2) (mul_sub (w ρ z) (view H ω z) (view V ω z)).symm

theorem absorb {x y : ℝ≥0∞} (hx : x ≠ ∞) (hy : y ≠ ∞)
    (h : x ≤ 2 * (ENNReal.ofReal (1/4) * x) + 2 * y) : x ≤ 4 * y := by
  rw [← ENNReal.toReal_le_toReal hx (by finiteness),ENNReal.toReal_mul,ENNReal.toReal_ofNat]
  have h' := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at h'
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_ofReal (by norm_num :
    (0:ℝ) ≤ 1/4)] at h'
  linarith

include e in
theorem unique (r : Params P F a M B R c S η δ)
    (h : Solution d D M S c W H L) (k : Solution d D M S c W V N)
    (hf : energy P η H ≠ ∞) (hv : energy P η V ≠ ∞) :
    ∀ᵐ ω ∂P, view H ω =ᵐ[slab] view V ω := by
  obtain ⟨X,j,hx⟩ := represented η h
  obtain ⟨Y,l,hy⟩ := represented η k
  have hd := energy_sub h.pred hf hv
  have u := diff e r h.pred k.pred hf hv hd j l
  rw [difference hx hy] at u
  have hz := absorb hd (show (0 : ℝ≥0∞) ≠ ∞ by simp)
    (u.trans (by rw [mul_zero,add_zero,two_mul]; exact le_self_add))
  rw [mul_zero] at hz
  have pd : PredictableField F (H-V) := Measurable.sub h.pred k.pred
  filter_upwards [zero_ae pd (le_antisymm hz bot_le)] with ω hw
  filter_upwards [hw] with z he
  exact sub_eq_zero.mp he

end Unified.Local20.Single
