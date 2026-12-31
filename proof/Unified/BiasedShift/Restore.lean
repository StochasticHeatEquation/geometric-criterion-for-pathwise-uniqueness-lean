import Unified.BiasedShift.Segment
import Unified.Local20.WindowClock

noncomputable section
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.BiasedShift
open Unified.Local16 Window05
open Unified.Local20.Window (coord coord_embedding affine_map)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {α : ℝ} {r s δ : ℝ≥0}

def physical (r s δ : ℝ≥0) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (r:ℝ) (time r s δ:ℝ))).prod volume

theorem time_map_segment (hs : 0 < s) (r δ : ℝ≥0) :
    (volume.restrict (Ioc (0:ℝ) (δ:ℝ))).map (fun v => (r:ℝ)+(s:ℝ)*v) =
      ENNReal.ofReal ((s:ℝ)⁻¹) • volume.restrict (Ioc (r:ℝ) (time r s δ:ℝ)) := by
  have hsp : 0 < (s:ℝ) := hs
  have he : (fun v => (r:ℝ)+(s:ℝ)*v) ⁻¹' Ioc (r:ℝ) (time r s δ:ℝ) = Ioc (0:ℝ) (δ:ℝ) := by
    ext v
    simp [time,NNReal.coe_add,NNReal.coe_mul,mul_pos_iff_of_pos_left hsp]
    intro _
    constructor
    · intro he; exact le_of_mul_le_mul_left he hsp
    · intro he; exact mul_le_mul_of_nonneg_left he hsp.le
  rw [← he,← Measure.restrict_map (by fun_prop) measurableSet_Ioc,
    affine_map hsp,Measure.restrict_smul]

theorem coord_map_segment (hs : 0 < s) (r δ : ℝ≥0) :
    (Clock.spaceTime δ).map (coord s r 0) =
      ENNReal.ofReal ((s:ℝ)⁻¹*(Real.sqrt (s:ℝ))⁻¹) • physical r s δ := by
  have hsp : 0 < (s:ℝ) := hs
  rw [Clock.spaceTime,coord,← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    time_map_segment hs,affine_map (Real.sqrt_pos.mpr hsp),Measure.prod_smul_left,
    Measure.prod_smul_right,smul_smul,← ENNReal.ofReal_mul (by positivity)]
  rfl

def restoreV (r s δ : ℝ≥0) (α : ℝ) (H : ℝ≥0 → Ω → ℝ → E)
    (t : ℝ≥0) (ω : Ω) (y : ℝ) :=
  if t ∈ Ioc r (time r s δ) then ((s:ℝ)^(ν α))⁻¹ • H ((t-r)/s) ω (back s y) else 0

theorem restoreV_scalar (r s δ : ℝ≥0) (α : ℝ) (H : ℝ≥0 → Ω → ℝ → ℝ) :
    restoreV r s δ α H = restore r s δ α H := by
  funext t ω y
  unfold restoreV restore
  split <;> simp [*,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem restoreV_meas {H : ℝ≥0 → Ω → ℝ → E} (hH : Unified.Tail.Pred (segment F r s) H)
    (ω : Ω) : Measurable (fun z : ℝ × ℝ => restoreV r s δ α H z.1.toNNReal ω z.2) := by
  have hm := hH.meas.comp (measurable_prodMk_left (x:=ω))
  unfold restoreV
  apply Measurable.ite
  · exact (measurable_real_toNNReal.comp measurable_fst) measurableSet_Ioc
  · have hc : Measurable (fun z : ℝ × ℝ => ((((z.1.toNNReal-r)/s:ℝ≥0):ℝ),back s z.2)) := by unfold back; fun_prop
    have hc' := (hm.comp hc).const_smul (((s:ℝ)^(ν α))⁻¹)
    convert hc' using 1
    ext z
    change (((s:ℝ)^(ν α))⁻¹ • H ((z.1.toNNReal-r)/s) ω (back s z.2)) =
      (((s:ℝ)^(ν α))⁻¹ • H ((((z.1.toNNReal-r)/s:ℝ≥0):ℝ).toNNReal) ω (back s z.2))
    rw [Real.toNNReal_coe]
  · exact measurable_const

theorem mass_scale_balance (ha : 0 < α) (hs : 0 < s) :
    ((s:ℝ)^(ν α))⁻¹ ^ α = (s:ℝ)⁻¹*(Real.sqrt (s:ℝ))⁻¹ := by
  have hs0 : 0 < (s:ℝ) := hs
  rw [← Real.rpow_neg hs0.le,← Real.rpow_mul hs0.le,Real.sqrt_eq_rpow,
    ← Real.rpow_neg hs0.le,← Real.rpow_neg_one,← Real.rpow_add hs0]
  congr 1
  unfold ν
  field_simp [ha.ne']
  ring

theorem restoreV_clock (ha : 0 < α) (hs : 0 < s) {H : ℝ≥0 → Ω → ℝ → E}
    (hH : Unified.Tail.Pred (segment F r s) H) (ω : Ω) :
    Unified.Tail.clock α r (time r s δ) (restoreV r s δ α H) ω = Unified.Tail.clock α 0 δ H ω := by
  let f := fun z : ℝ × ℝ => ‖restoreV r s δ α H z.1.toNNReal ω z.2‖ₑ ^ α
  let g := fun z : ℝ × ℝ => ‖H z.1.toNNReal ω z.2‖ₑ ^ α
  have hf : Measurable f := (restoreV_meas (α:=α) hH ω).eNorm.pow_const α
  have hg : Measurable g := ((hH.meas.comp (measurable_prodMk_left (x:=ω))).eNorm.pow_const α)
  have hs0 : 0 < (s:ℝ) := hs
  have hc : 0 < (s:ℝ)⁻¹*(Real.sqrt (s:ℝ))⁻¹ := by positivity
  let c₀ := ENNReal.ofReal ((s:ℝ)⁻¹*(Real.sqrt (s:ℝ))⁻¹)
  have hc0 : c₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hct : c₀ ≠ ∞ := ENNReal.ofReal_ne_top
  have hmap : ∫⁻ z, f (coord s r 0 z) ∂Clock.spaceTime δ =
      c₀ * ∫⁻ y, f y ∂physical r s δ := by
    rw [← (coord_embedding hs0 (r:ℝ) 0).lintegral_map f,coord_map_segment hs,
      lintegral_smul_measure]
    rfl
  have hpoint : ∀ᵐ z ∂Clock.spaceTime δ, f (coord s r 0 z) = c₀ * g z := by
    rw [RegularizedBounds.window]
    filter_upwards [ae_restrict_mem (RegularizedBounds.strip_meas δ)] with z hz
    have hz0 : 0 ≤ z.1 := hz.1.1.le
    have hzδ : z.1.toNNReal ≤ δ := Real.toNNReal_le_iff_le_coe.mpr hz.1.2.le
    have ht : ((r:ℝ)+(s:ℝ)*z.1).toNNReal = time r s z.1.toNNReal := by
      apply NNReal.coe_injective
      change (((r:ℝ)+(s:ℝ)*z.1).toNNReal:ℝ) = _
      simp [time,hz0]
      exact add_nonneg r.val_nonneg (mul_nonneg hs0.le hz0)
    have htime : time r s z.1.toNNReal ∈ Ioc r (time r s δ) :=
      ⟨by simpa only [time_zero] using (time_strict r hs).lt_iff_lt.mpr (Real.toNNReal_pos.mpr hz.1.1),time_mono r s hzδ⟩
    have hback : back s (Real.sqrt (s:ℝ)*z.2) = z.2 := by unfold back; exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hs0).ne'
    have hinv : (time r s z.1.toNNReal-r)/s = z.1.toNNReal := by rw [time,add_tsub_cancel_left,mul_div_cancel_left₀ _ hs.ne']
    change ‖restoreV r s δ α H ((r:ℝ)+(s:ℝ)*z.1).toNNReal ω (0+Real.sqrt (s:ℝ)*z.2)‖ₑ^α = c₀*‖H z.1.toNNReal ω z.2‖ₑ^α
    rw [zero_add,ht,restoreV,ite_eq_left htime,hinv,hback,eNorm_smul]
    rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le,Real.eNorm_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hs0.le _))]
    change (ENNReal.ofReal (((s:ℝ)^(ν α))⁻¹))^α * _ = _
    have he : (ENNReal.ofReal (((s:ℝ)^(ν α))⁻¹))^α = c₀ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hs0.le _)) ha.le]
      exact congrArg ENNReal.ofReal (mass_scale_balance ha hs)
    rw [he]
  rw [lintegral_congr_ae hpoint,lintegral_const_mul' _ _ hct] at hmap
  rw [mul_comm c₀ _, mul_comm c₀ _] at hmap
  have heq := (ENNReal.mul_left_inj hc0 hct).mp hmap
  unfold Unified.Tail.clock Clock.spaceTime at *
  rw [NNReal.coe_zero]
  rw [← lintegral_prod _ hf.aemeasurable,← lintegral_prod _ hg.aemeasurable]
  exact heq.symm

end Unified.BiasedShift
