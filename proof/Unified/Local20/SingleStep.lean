import Unified.Local20.SingleKnown
import Unified.Local20.SingleFactor

/-! The actual Picard step on one probability space. Neither the
input nor the stochastic integral is selected on a different law. -/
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

structure Params (P : Measure Ω) (F : Filtration ℝ≥0 m) (a : Index)
    (M B R : ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ) (S : Set ℝ) (η : ℝ≥0) (δ : ℝ) : Prop where
  cap : 0 < M
  nonneg : 0 ≤ B
  radius : 0 ≤ R
  coeff : Coefficient P B (view c)
  support : Supported P R (view c)
  pred : PredictableField F c
  meas : MeasurableSet S
  sub : S ⊆ Ioc 0 M
  decay : Small η δ
  half : factor a M B R δ ≤ ENNReal.ofReal (1/4)

def base (η : ℝ≥0) (W : Ω → Conv.Space) (ω : Ω) := discount η (W ω)

def Step (d : HilbertBasis κ ℝ Conv.Space) (D : MarkedPRM a P F) (M : ℝ) (η : ℝ≥0)
    (S : Set ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ) (W : Ω → Conv.Space)
    (H : ℝ≥0 → Ω → ℝ → ℝ) (Y : Ω → Hilbert) :=
  ∃ L, Tail.Jump d D (rawDriver (linearInput (view c) (view H))) 0 1 (region S) L ∧
    Y = base η W + (image η L 1 - fee a M η (view c) H)

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem pred_view (p : PredictableField F H) : Tail.Pred F (readField (view H)) := by
  rw [Cap.read_view]
  exact p

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem product_meas (pc : PredictableField F c) (p : PredictableField F H) :
    Measurable (Function.uncurry (linearInput (view c) (view H))) :=
  (show Tail.Pred F c from pc).meas.mul (show Tail.Pred F H from p).meas

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem mix_meas {g : Ω → Field} (hm : Measurable (Function.uncurry g)) :
    Measurable (fun ω => mix slab id (g ω)) :=
  (hm.smul (heatAtom_meas.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

omit [F.IsRightContinuous] in
theorem known_fee (η : ℝ≥0) (a : Index) (M : ℝ)
    (pc : PredictableField F c) (p : PredictableField F H)
    (hi : ∀ᵐ ω ∂P, Integrable (linearInput (view c) (view H) ω) slab) :
    Known F (fee a M η (view c) H) := by
  have hk := known_mix η (product_meas pc p)
    (fun s _ y => sections (input_pred (pred_view pc) p) s y) hi
  intro n q
  simp only [fee,Cap.potential,map_smul,real_inner_smul_right]
  exact measurable_const.mul (hk n q)

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem fee_meas (η : ℝ≥0) (a : Index) (M : ℝ)
    (pc : PredictableField F c) (p : PredictableField F H) :
    Measurable (fee a M η (view c) H) :=
  (discount η).continuous.measurable.comp
    ((measurable_const (a := Cap.tail a M)).smul (mix_meas (product_meas pc p)))

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem image_meas (η : ℝ≥0)
    (j : Tail.Jump d D (rawDriver (linearInput b (view H))) 0 1 (region S) L) :
    Measurable (image η L 1) :=
  (discount η).continuous.measurable.comp ((j.1 1).mono (F.le _) le_rfl)

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem mem_of_cost {X : Ω → Hilbert} (hm : Measurable X) (hf : cost P X ≠ ∞) : MemLp X 2 P := by
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hm.aestronglyMeasurable]
  simpa [cost] using lt_top_iff_ne_top.mpr hf

include e in
theorem step [Countable κ] (d : HilbertBasis κ ℝ Conv.Space) (D : MarkedPRM a P F)
    (r : Params P F a M B R c S η δ) (hk : Known F (base η W))
    (hw : MemLp (base η W) 2 P) (p : PredictableField F H) (hf : energy P η H ≠ ∞) :
    ∃ Y, Step d D M η S c W H Y ∧ Known F Y ∧ MemLp Y 2 P := by
  have px := input_pred (pred_view r.pred) p
  have hx := plain_mem p hf
  have hc := clock a r.nonneg r.radius r.coeff r.support p hx
  obtain ⟨L,j⟩ := Tail.jump_exists d D (raw_pred px) (region_meas r.meas) hc
  have hz := known_image η r.meas px hc j
  have hd := known_fee η a M r.pred p (integrable_input r.coeff r.support hx)
  have hi := image_meas η j
  have he := step_bound e r.decay r.cap r.meas r.sub r.coeff r.support
    (pred_view r.pred) p hf hi (scalar_discount η (raw_pred px) r.meas hc j)
  have hl := he.trans (mul_le_mul_left r.half _)
  refine ⟨_,⟨L,j,rfl⟩,?_,hw.add (mem_of_cost (hi.sub (fee_meas η a M r.pred p))
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) hl))⟩
  intro n q
  simp only [Pi.add_apply,Pi.sub_apply,inner_add_right,inner_sub_right]
  exact (hk n q).add ((hz n q).sub (hd n q))

include e in
theorem diff (r : Params P F a M B R c S η δ)
    (p : PredictableField F H) (q : PredictableField F V)
    (hf : energy P η H ≠ ∞) (hv : energy P η V ≠ ∞) (hd : energy P η (H-V) ≠ ∞)
    {X Y : Ω → Hilbert} (j : Step d D M η S c W H X) (k : Step d D M η S c W V Y) :
    cost P (X-Y) ≤ ENNReal.ofReal (1/4) * energy P η (H-V) := by
  obtain ⟨L,j,rfl⟩ := j
  obtain ⟨N,k,rfl⟩ := k
  have hx := plain_mem p hf
  have hy := plain_mem q hv
  have pb := pred_view r.pred
  have hj := scalar_discount η (raw_pred (input_pred pb p)) r.meas
    (clock a r.nonneg r.radius r.coeff r.support p hx) j
  have hk := scalar_discount η (raw_pred (input_pred pb q)) r.meas
    (clock a r.nonneg r.radius r.coeff r.support q hy) k
  have pd : PredictableField F (H-V) := Measurable.sub p q
  have h := step_bound e r.decay r.cap r.meas r.sub r.coeff r.support pb pd hd
    ((image_meas η j).sub (image_meas η k)) (scalar_sub hj hk)
  refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_left r.half _))
  apply lintegral_congr_ae
  filter_upwards [fee_sub a M η r.coeff r.support hx hy] with ω he
  simp only [Pi.sub_apply] at he
  simp only [Pi.add_apply,Pi.sub_apply,← he,add_sub_add_left_eq_sub]
  rw [sub_sub_sub_comm]

end Unified.Local20.Single
