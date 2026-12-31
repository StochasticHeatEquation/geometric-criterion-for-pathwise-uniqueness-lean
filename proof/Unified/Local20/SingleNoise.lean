import Unified.Local20.SingleDrift

/-! Uniform discounted noise estimate. The multiplier is used with
its original predictable representative throughout. -/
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


def emit (η : ℝ≥0) (b : Ω → Field) (H : ℝ≥0 → Ω → ℝ → ℝ)
    (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  discount η (rawDriver (linearInput b (view H)) s ω y)

def image (η : ℝ≥0) (L : ℝ≥0 → Ω → Conv.Space) (s : ℝ≥0) (ω : Ω) :=
  discount η (L s ω)

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem input_pred (pb : Tail.Pred F (readField b)) (p : PredictableField F H) :
    Tail.Pred F (readField (linearInput b (view H))) :=
  linear_pred pb (by rw [Cap.read_view]; exact p)

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem emit_pred (η : ℝ≥0) (pb : Tail.Pred F (readField b)) (p : PredictableField F H) :
    Tail.Pred F (emit η b H) :=
  (raw_pred (input_pred pb p)).comp (f := discount η) (discount η).continuous.measurable

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem emit_bound (h : Small η δ) (hb : Coefficient P B b) (H : ℝ≥0 → Ω → ℝ → ℝ) :
    square P (emit η b H) ≤ (ENNReal.ofReal δ * ‖B‖ₑ)^2 * energy P η H := by
  rw [square,energy,← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono_ae
  filter_upwards [hb.bound] with ω hw
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono_ae
  filter_upwards [hw,slab_time_ae] with y hy ht
  have he : ‖b ω y‖ₑ ≤ ‖B‖ₑ := by
    rw [Real.eNorm_of_nonneg hy.1,Real.eNorm_of_nonneg (hy.1.trans hy.2)]
    exact ENNReal.ofReal_le_ofReal hy.2
  have ha : ‖discount η (Conv.atom 1 y.1.toNNReal y.2)‖ₑ ≤
      ENNReal.ofReal δ * ‖w η y‖ₑ := atom_bound h y ht.1
  simp only [emit,rawDriver,linearInput,Pi.mul_apply,Real.coe_toNNReal _ ht.1,Prod.mk.eta,
    map_smul,eNorm_smul,eNorm_mul,← mul_pow]
  apply pow_le_pow_left
  exact (mul_le_mul' (mul_le_mul_left he _) ha).trans_eq (by ring)

omit [F.IsRightContinuous] in
include e in
theorem noise_bound (h : Small η δ) (hb : Coefficient P B b)
    (pb : Tail.Pred F (readField b)) (p : PredictableField F H)
    (hf : energy P η H ≠ ∞) (hs : MeasurableSet S) (hp : S ⊆ Ioi 0)
    (hv : variance a S ≠ ∞) {Z : ℝ≥0 → Ω → Hilbert}
    (hz : Measurable (Z 1)) (j : Scalar D S (emit η b H) Z) :
    cost P (Z 1) ≤ variance a S * (ENNReal.ofReal δ * ‖B‖ₑ)^2 * energy P η H := by
  have he := emit_bound h hb H
  have hn := ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hf) he
  rw [cost,vector_iso e (emit_pred η pb p) hs hp hv hn hz j,mul_assoc]
  exact mul_le_mul_right he _

theorem scalar_sub (j : Scalar D S (emit η b H) (image η L))
    (k : Scalar D S (emit η b V) (image η N)) :
    Scalar D S (emit η b (H-V)) (image η L - image η N) := by
  intro x
  have h := (j x).sub (k x)
  have he : part S (fun s ω y => ⟪x,emit η b H s ω y⟫_ℝ) -
      part S (fun s ω y => ⟪x,emit η b V s ω y⟫_ℝ) =
      part S (fun s ω y => ⟪x,emit η b (H-V) s ω y⟫_ℝ) := by
    funext z
    have hv : view (H-V) = view H - view V := rfl
    simp only [part,markedSlice,indicator,emit,hv,input_sub,rawDriver,Pi.sub_apply,
      sub_smul,map_sub,inner_sub_right,sub_mul]
    split <;> simp
  rw [he] at h
  simp only [Pi.sub_apply,inner_sub_right]
  exact h

end Unified.Local20.Single
