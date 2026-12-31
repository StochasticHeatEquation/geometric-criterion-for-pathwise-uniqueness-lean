import Unified.Local20.SingleNoise

/-! One contraction factor for every measurable sub-band of (0,M]. -/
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


def factor (a : Index) (M B R δ : ℝ) :=
  2 * (variance a (Ioc 0 M) * (ENNReal.ofReal δ * ‖B‖ₑ)^2) +
  2 * (‖Cap.tail a M‖ₑ * ENNReal.ofReal δ * size B R)^2

theorem choose_discount (a : Index) (hm : 0 < M) (B R : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ factor a M B R δ ≤ ENNReal.ofReal (1/4) ∧
      ∃ η : ℝ≥0, Small η δ := by
  let A := variance a (Ioc 0 M)
  let C := ‖Cap.tail a M‖ₑ
  let E := size B R
  have hA : A ≠ ∞ := variance_fin a hm
  have hE : E ≠ ∞ := size_fin _ _
  have hC : C ≠ ∞ := eNorm_ne_top
  let f := fun t : ℝ => 2 * (A.toReal * (t * ‖B‖)^2) + 2 * (C.toReal * t * E.toReal)^2
  have hf : Continuous f := by unfold f; fun_prop
  have hn : f 0 < 1/4 := by norm_num [f]
  have he := (hf.continuousWithinAt (s := Ioi (0:ℝ))).eventually (gt_mem_nhds hn)
  obtain ⟨δ,hl,hd⟩ := (he.and (show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin)).exists
  refine ⟨δ,hd,?_,small hd⟩
  change 2 * (A * (ENNReal.ofReal δ * ‖B‖ₑ)^2) +
    2 * (C * ENNReal.ofReal δ * E)^2 ≤ _
  rw [← ENNReal.toReal_le_toReal (by finiteness) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hd.le,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/4),ENNReal.toReal_ofNat,toReal_eNorm]
  exact hl.le

theorem sub_sq {E : Type*} [NormedAddCommGroup E] (x y : E) :
    ‖x-y‖ₑ ^ 2 ≤ 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 := by
  have h := ENNReal.ofReal_le_ofReal (show ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 by
    nlinarith [sq_nonneg (‖x‖ - ‖y‖),pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2])
  rw [ENNReal.ofReal_add (by positivity) (by positivity)] at h
  simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,ENNReal.ofReal_ofNat] using h

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem cost_sub {X : Ω → Hilbert} (Y : Ω → Hilbert) (hm : Measurable X) (P : Measure Ω) :
    cost P (X-Y) ≤ 2 * cost P X + 2 * cost P Y := by
  unfold cost
  refine (lintegral_mono fun ω => sub_sq (X ω) (Y ω)).trans ?_
  rw [lintegral_add_left (show Measurable (fun x => 2 * ‖X x‖ₑ ^ 2) from
    measurable_const.mul (hm.eNorm.pow_const (2:ℕ))),
    lintegral_const_mul' _ _ (by finiteness),lintegral_const_mul' _ _ (by finiteness)]

omit [F.IsRightContinuous] in
include e in
theorem step_bound (h : Small η δ) (hm : 0 < M) (hs : MeasurableSet S)
    (hp : S ⊆ Ioc 0 M) (hb : Coefficient P B b) (hr : Supported P R b)
    (pb : Tail.Pred F (readField b)) (p : PredictableField F H)
    (hf : energy P η H ≠ ∞) {Z : ℝ≥0 → Ω → Hilbert}
    (hz : Measurable (Z 1)) (j : Scalar D S (emit η b H) Z) :
    cost P (Z 1 - fee a M η b H) ≤ factor a M B R δ * energy P η H := by
  have hn := variance_mono a hp
  have hv := ne_top_of_le_ne_top (variance_fin a hm) hn
  have hx := noise_bound e h hb pb p hf hs (fun _ hz => (hp hz).1) hv hz j
  have hy := fee_bound a M h hb hr p (plain_mem p hf)
  rw [factor,add_mul,mul_assoc 2,mul_assoc 2]
  refine (cost_sub _ hz P).trans (add_le_add (mul_le_mul_right ?_ _) (mul_le_mul_right hy _))
  exact hx.trans (mul_le_mul_left (mul_le_mul_left hn _) _)

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem fee_sub (a : Index) (M : ℝ) (η : ℝ≥0) (hb : Coefficient P B b)
    (hr : Supported P R b) (hh : ∀ᵐ ω ∂P, MemLp (view H ω) 2 slab)
    (hv : ∀ᵐ ω ∂P, MemLp (view V ω) 2 slab) :
    fee a M η b H - fee a M η b V =ᵐ[P] fee a M η b (H-V) := by
  filter_upwards [integrable_input hb hr hh,integrable_input hb hr hv] with ω h1 h2
  have he : view (H-V) = view H - view V := rfl
  simp only [Pi.sub_apply,fee,he,input_sub,Cap.potential,mix]
  rw [← map_sub,← smul_sub,← integral_sub (mix_int measurable_id h1) (mix_int measurable_id h2)]
  simp only [sub_smul]

end Unified.Local20.Single
