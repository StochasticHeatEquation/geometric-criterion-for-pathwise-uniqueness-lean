import L13Discrete
import Unified.LinearUnique16.State

/- A genuine one-dimensional heat step on H, controlled by the free
   heat kernel. The operators act on zero extensions in the same H.
   Weighted Cauchy--Schwarz specializes the argument in B115 Base. -/
noncomputable section
open MeasureTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace OrderChain.HeatStep
open OrderChain.Rank (H)
open Unified Unified.Theory10 Unified.LinearInputs16 Unified.LinearInputs16.Unique
set_option maxHeartbeats 650000

variable {t : ℝ}

structure Kernel (t : ℝ) where
  pos : 0 < t
  k : ℝ → ℝ → ℝ
  meas : Measurable (Function.uncurry k)
  dom : ∀ x y, ‖k x y‖ ≤ heatKernel t (x-y)

lemma cauchy {μ : Measure ℝ} {f g : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ q, f q * g q ∂μ)^2 ≤ (∫⁻ q, f q ∂μ) * ∫⁻ q, f q * g q ^ 2 ∂μ := by
  let a := fun q => f q ^ (1/2:ℝ)
  have ha : Measurable a := hf.pow_const _
  have hh := pow_le_pow_left₀ zero_le (ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    Real.HolderConjugate.two_two ha.aemeasurable (ha.mul hg).aemeasurable) 2
  have hh' (q) : a q * (a q * g q) = f q * g q := by rw [← mul_assoc,← sq]; exact congrArg (· * g q) (Unified.LinearInputs16.halfSq _)
  simp only [Pi.mul_apply,hh',mul_pow,Unified.LinearInputs16.halfSq,ENNReal.rpow_ofNat,a] at hh
  exact hh


lemma mass (ht : 0 < t) (x : ℝ) :
    (∫⁻ y, ENNReal.ofReal (heatKernel t (x-y))) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel_sub ht x)
    (ae_of_all _ fun _ => heatKernel_nonneg _ _),integral_heatKernel_sub ht]
  simp

lemma mass_rev (ht : 0 < t) (x : ℝ) :
    (∫⁻ y, ENNReal.ofReal (heatKernel t (y-x))) = 1 := by
  refine Eq.trans (lintegral_congr ?_) (mass ht x)
  intro y
  rw [← heatKernel_neg,neg_sub]

namespace Kernel
variable (K : Kernel t)

def smooth (u : H) (x : ℝ) := ∫ y, K.k x y * u y

lemma row (x : ℝ) : MemLp (K.k x) 2 volume := by
  have hm : Measurable (K.k x) := K.meas.comp (measurable_const.prodMk measurable_id)
  refine (memLp_two_heatKernel_sub K.pos x).mono hm.aestronglyMeasurable ?_
  exact ae_of_all _ fun y => (K.dom x y).trans (le_abs_self _)

lemma meas_smooth (u : H) : Measurable (K.smooth u) := by
  have hm : Measurable (fun p : ℝ × ℝ => K.k p.1 p.2 * u p.2) :=
    K.meas.mul ((Lp.stronglyMeasurable u).measurable.comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

theorem schur (u : H) :
    (∫⁻ x, ‖K.smooth u x‖ₑ ^ 2) ≤ ∫⁻ y, ‖u y‖ₑ ^ 2 := by
  let p := fun x y => ENNReal.ofReal (heatKernel t (x-y))
  have hm : Measurable (Function.uncurry p) :=
    (heatMeas.comp (measurable_const.prodMk (measurable_fst.sub measurable_snd))).ennreal_ofReal
  have hu := (Lp.stronglyMeasurable u).measurable.eNorm
  have hk : Measurable (fun z : ℝ × ℝ => p z.1 z.2 * ‖u z.2‖ₑ ^ 2) :=
    hm.mul ((hu.comp measurable_snd).pow_const _)
  refine le_trans (b:=∫⁻ x, ∫⁻ y, p x y * ‖u y‖ₑ ^ 2) ?_ ?_
  · apply lintegral_mono
    intro x
    have hb : ‖K.smooth u x‖ₑ ≤ ∫⁻ y, p x y * ‖u y‖ₑ := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono ?_)
      intro y
      change ‖K.k x y * u y‖ₑ ≤ p x y * ‖u y‖ₑ
      rw [eNorm_mul,← ofReal_norm]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (K.dom x y)) zero_le
    have hx : Measurable (p x) := (heatMeas.comp (measurable_const.prodMk
      (measurable_const.sub measurable_id))).ennreal_ofReal
    refine (pow_le_pow_left₀ zero_le hb 2).trans (le_trans (cauchy hx hu) ?_)
    rw [show (∫⁻ y, p x y) = 1 from mass K.pos x,one_mul]
  rw [lintegral_lintegral_swap hk.aemeasurable]
  apply lintegral_mono
  intro y
  have hy : Measurable (fun x => p x y) := (heatMeas.comp (measurable_const.prodMk
    (measurable_id.sub measurable_const))).ennreal_ofReal
  dsimp only
  rw [lintegral_mul_const _ hy,show (∫⁻ x, p x y) = 1 from mass_rev K.pos y,one_mul]

lemma mem (u : H) : MemLp (K.smooth u) 2 volume := by
  have hf := ENNReal.pow_ne_top (n:=2) (Lp.memLp u).eLpNorm_lt_top.ne
  rw [lp_sq (Lp.aestronglyMeasurable u)] at hf
  have hh := ne_top_of_le_ne_top hf (K.schur u)
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    (K.meas_smooth u).aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat] using lt_top_iff_ne_top.mpr hh

def linear : H →ₗ[ℝ] H where
  toFun u := (K.mem u).toLp _
  map_add' x y := by
    apply Lp.ext
    refine (K.mem (x+y)).coeFn_toLp.trans (EventuallyEq.trans ?_
      (Lp.coeFn_add ((K.mem x).toLp _) ((K.mem y).toLp _)).symm)
    filter_upwards [(K.mem x).coeFn_toLp,(K.mem y).coeFn_toLp] with z hx hy
    have a : Integrable (fun y => K.k z y * x y) := (K.row z).integrable_mul (Lp.memLp x)
    have b : Integrable (fun w => K.k z w * y w) := (K.row z).integrable_mul (Lp.memLp y)
    rw [Pi.add_apply,hx,hy,smooth,smooth,smooth,← integral_add a b]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add x y] with r hr
    simp only [hr,Pi.add_apply,mul_add]
  map_smul' c x := by
    apply Lp.ext
    refine (K.mem (c • x)).coeFn_toLp.trans (EventuallyEq.trans ?_
      (Lp.coeFn_smul c ((K.mem x).toLp _)).symm)
    filter_upwards [(K.mem x).coeFn_toLp] with z hx
    rw [Pi.smul_apply,hx,smooth,smooth,← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c x] with r hr
    rw [hr,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]

lemma linear_norm (x : H) : ‖K.linear x‖ ≤ ‖x‖ := by
  have hh := K.schur x
  rw [← lp_sq (K.mem x).aestronglyMeasurable,← lp_sq (Lp.aestronglyMeasurable x),
    ← Lp.eNorm_toLp (K.mem x),← Lp.eNorm_def] at hh
  change ‖K.linear x‖ₑ ^ 2 ≤ ‖x‖ₑ ^ 2 at hh
  have h := ENNReal.toReal_mono (ENNReal.pow_ne_top eNorm_ne_top) hh
  rw [ENNReal.toReal_pow,ENNReal.toReal_pow,toReal_eNorm,toReal_eNorm] at h
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (norm_nonneg _) h

def op : H →L[ℝ] H := K.linear.mkContinuous 1 fun x => by
  rw [one_mul]
  exact K.linear_norm x

theorem contract (x : H) : ‖K.op x‖ ≤ ‖x‖ := K.linear_norm x

theorem formula (x : H) : ∀ᵐ y ∂volume, K.op x y = ∫ z, K.k y z * x z :=
  (K.mem x).coeFn_toLp

theorem order (J : Kernel t) (h : ∀ x y, 0 ≤ K.k x y ∧ K.k x y ≤ J.k x y) :
    Rank.Preserves K.op J.op :=
  Rank.kernel_step K.formula J.formula (ae_of_all _ fun x =>
    ⟨K.row x,J.row x,ae_of_all _ (h x)⟩)

end Kernel

def rows {A : Heat} {K : Rows A} (hd : KernelDom K) {r s : ℝ≥0} (hs : s < r) :
    Kernel ((r:ℝ)-s) where
  pos := sub_pos.mpr (NNReal.coe_lt_coe.mpr hs)
  k x y := K.kernel (r,x) (s,y)
  meas := K.meas.comp ((measurable_const.prodMk measurable_fst).prodMk
    (measurable_const.prodMk measurable_snd))
  dom := hd r s hs

def free (ht : 0 < t) : Kernel t where
  pos := ht
  k x y := heatKernel t (x-y)
  meas := heatMeas.comp (measurable_const.prodMk (measurable_fst.sub measurable_snd))
  dom := fun _ _ => (Real.norm_of_nonneg (heatKernel_nonneg _ _)).le

theorem dominated (K : Kernel t) (hk : ∀ x y, 0 ≤ K.k x y) :
    Rank.Preserves K.op (free K.pos).op := by
  apply K.order
  intro x y
  exact ⟨hk x y,(le_abs_self _).trans (K.dom x y)⟩

end OrderChain.HeatStep
#check OrderChain.HeatStep.rows
#print axioms OrderChain.HeatStep.Kernel.op
#print axioms OrderChain.HeatStep.Kernel.contract
#print axioms OrderChain.HeatStep.Kernel.order
#print axioms OrderChain.HeatStep.dominated
