import Unified.Local20.SingleEnergy
import Unified.Local20.SingleAdapt

/-! Compact support permits a direct Cauchy--Schwarz bound on the
deterministic tail potential, with the very same discounted atom. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Single
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

open Cap (view)
def boundField (B R : ℝ) : Field :=
  ((univ : Set ℝ) ×ˢ Icc (-R) R).indicator (fun _ => B)

def size (B R : ℝ) := eLpNorm (boundField B R) 2 slab

theorem size_fin (B R : ℝ) : size B R ≠ ∞ := by
  have hs : slab (univ ×ˢ Icc (-R) R) ≠ ∞ := by
    unfold slab
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) measure_Icc_lt_top.ne
  exact (memLp_indicator_const 2 (MeasurableSet.univ.prod measurableSet_Icc).nullMeasurableSet
    B (Or.inr hs)).eLpNorm_lt_top.ne

theorem size_bound {b : Field} {B R : ℝ} (hb : Measurable b)
    (h : ∀ᵐ y ∂slab, b y ∈ Icc (0:ℝ) B) (hs : ∀ᵐ y ∂slab, R < |y.2| → b y = 0) :
    eLpNorm b 2 slab ≤ size B R := by
  apply eLpNorm_mono_ae hb.aestronglyMeasurable
  filter_upwards [h,hs] with y hy hys
  by_cases hh : |y.2| ≤ R
  · rw [boundField,indicator_of_mem (show y ∈ univ ×ˢ Icc (-R) R from
      ⟨mem_univ _,abs_le.mp hh⟩),Real.norm_of_nonneg hy.1]
    exact hy.2.trans (le_abs_self _)
  · rw [hys (not_le.mp hh),norm_zero]
    exact norm_nonneg _

theorem atom_bound {η : ℝ≥0} {δ : ℝ} (h : Small η δ) (y : Plane) (ht : 0 ≤ y.1) :
    ‖discount η (heatAtom y)‖ₑ ≤ ENNReal.ofReal δ * ‖w η y‖ₑ := by
  have he := h y.1.toNNReal y.2
  simp only [w,Real.coe_toNNReal _ ht] at he
  rw [← ofReal_norm,Real.eNorm_of_nonneg (w_pos _ _).le,
    mul_comm (ENNReal.ofReal δ),← ENNReal.ofReal_mul (w_pos _ _).le,mul_comm (w η y)]
  exact ENNReal.ofReal_le_ofReal he

theorem mix_bound {η : ℝ≥0} {δ : ℝ} (h : Small η δ)
    {b f : Field} (hm : Measurable b) (hf : Measurable f) (hi : Integrable (b*f) slab) :
    ‖discount η (mix slab id (b*f))‖ₑ ≤
      ENNReal.ofReal δ * (eLpNorm b 2 slab * eLpNorm (w η • f) 2 slab) := by
  rw [mix,← (discount η).integral_comp_comm (mix_int measurable_id hi),← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_lintegral_norm _)).trans
    (ENNReal.ofReal_toReal_le.trans ?_)
  have hh : eLpNorm (b • (w η • f)) 1 slab ≤
      eLpNorm b 2 slab * eLpNorm (w η • f) 2 slab :=
    eLpNorm_smul_le_mul_eLpNorm_of_pos zero_lt_one
  refine le_trans ?_ (mul_le_mul_right hh _)
  rw [eLpNorm_one_eq_lintegral_eNorm
    (hm.smul ((w_meas η).smul hf)).aestronglyMeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [slab_time_ae] with y hy
  simp only [ofReal_norm,id_eq,map_smul,Pi.mul_apply,smul_eq_mul,eNorm_mul,
    eNorm_smul]
  exact (mul_le_mul_right (atom_bound h y hy.1) _).trans_eq (by ring)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {η : ℝ≥0} {H V : ℝ≥0 → Ω → ℝ → ℝ}

variable {b : Ω → Field} {B R δ : ℝ}

def fee (a : Index) (M : ℝ) (η : ℝ≥0) (b : Ω → Field)
    (H : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) :=
  discount η (Cap.potential a M (linearInput b (view H) ω))

theorem fee_bound (a : Index) (M : ℝ) (h : Small η δ)
    (hb : Coefficient P B b) (hs : Supported P R b)
    (p : PredictableField F H) (hf : ∀ᵐ ω ∂P, MemLp (view H ω) 2 slab) :
    cost P (fee a M η b H) ≤
      (‖Cap.tail a M‖ₑ * ENNReal.ofReal δ * size B R) ^ 2 * energy P η H := by
  unfold cost energy
  rw [← lintegral_const_mul' _ _ (by have := size_fin B R; finiteness)]
  apply lintegral_mono_ae
  filter_upwards [hb.meas,hb.bound,hs,integrable_input hb hs hf] with ω hm hbb hss hi
  have hy := density_meas p ω
  have hw : AEStronglyMeasurable (w η • view H ω) slab :=
    ((w_meas η).smul hy).aestronglyMeasurable
  change ‖fee a M η b H ω‖ₑ ^ 2 ≤ _ * ∫⁻ y, ‖(w η • view H ω) y‖ₑ ^ 2 ∂slab
  rw [← sq_norm hw,← mul_pow,fee,Cap.potential,map_smul,eNorm_smul]
  apply pow_le_pow_left
  refine (mul_le_mul_right (mix_bound h hm hy hi) _).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_right (mul_le_mul_right (mul_le_mul_left (size_bound hm hbb hss) _) _) _

end Unified.Local20.Single
