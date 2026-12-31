import Unified.HolderChainGrid
import Unified.RegularPerturb

/-! A summable majorant for the dyadic increments. Its integral estimate
depends on the moment parameters alone. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular.Chain
open Unified.Shift Unified.Shift.Endpoint

def charge (q ρ : ℝ) (m : ℕ) (i : ℤ) (v : C(ℝ,ℝ≥0)) : ℝ≥0∞ :=
  ENNReal.ofReal |((v (grid m i) : ℝ) - v (grid m (i+1))) / ρ^m| ^ q

def budget (q ρ : ℝ) (v : C(ℝ,ℝ≥0)) : ℝ≥0∞ :=
  ∑' m, ∑ i ∈ edges m, charge q ρ m i v

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {q H ρ : ℝ} {K : ℝ≥0∞} {v : Ω → C(ℝ,ℝ≥0)}

private lemma charge_meas (hv : Measurable v) (m : ℕ) (i : ℤ) :
    Measurable (fun ω => charge q ρ m i (v ω)) := by
  have hm (x : ℝ) : Measurable (fun ω => (v ω x : ℝ)) :=
    NNReal.continuous_coe.measurable.comp ((ContinuousMap.measurable_eval x).comp hv)
  exact (continuous_abs.measurable.comp (((hm _).sub (hm _)).div_const _)).ennreal_ofReal.pow_const q

private lemma swap_power {x : ℝ} (hx : 0 ≤ x) (m : ℕ) (a : ℝ) :
    (x^m)^a = (x^a)^m := by
  rw [← Real.rpow_natCast_mul hx,mul_comm,Real.rpow_mul_natCast hx]

private lemma charge_bound (hq : 0 < q) (hH : 0 < H) (hr : 0 < ρ)
    (h : ∀ x z : ℝ, |x-z| ∈ Ioc (0:ℝ) 1 →
      (∫⁻ ω, ENNReal.ofReal |((v ω x : ℝ) - v ω z) / |x-z|^H| ^ q ∂Q) ≤ K)
    (m : ℕ) (i : ℤ) :
    (∫⁻ ω, charge q ρ m i (v ω) ∂Q) ≤ K * ENNReal.ofReal ((ratio q (H*q) ρ)^m) := by
  let x := grid m i
  let z := grid m (i+1)
  let D := fun ω => (v ω x : ℝ) - v ω z
  have hd : |x-z| = (1/2:ℝ)^m := by
    unfold x z grid
    rw [← sub_div,Int.cast_add,Int.cast_one,sub_add_cancel_left,abs_div,
      abs_neg,abs_one,abs_of_pos (by positivity),div_pow,one_pow]
  have hs : |x-z| ∈ Ioc (0:ℝ) 1 := by
    rw [hd]
    exact ⟨by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩
  have ha : (∫⁻ ω, ENNReal.ofReal |D ω| ^ q ∂Q) ≤ K * ENNReal.ofReal |x-z| ^ (H*q) := by
    rw [rescale D hs.1 hq hH]
    exact mul_le_mul_left (h x z hs) _
  have hp : 0 < (ρ^m)^q := by positivity
  have he (ω) : charge q ρ m i (v ω) =
      ENNReal.ofReal |D ω| ^ q * (ENNReal.ofReal ((ρ^m)^q))⁻¹ := by
    change ENNReal.ofReal |D ω / ρ^m| ^ q = _
    rw [abs_div,abs_of_pos (pow_pos hr _),ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le,
      Real.div_rpow (abs_nonneg _) (by positivity),ENNReal.ofReal_div_of_pos hp,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le,div_eq_mul_inv]
  simp_rw [he]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hp).ne')]
  refine (mul_le_mul_left ha _).trans_eq ?_
  rw [hd,ENNReal.ofReal_rpow_of_nonneg (by positivity) (mul_pos hH hq).le,ratio,
    div_pow ((1/2:ℝ)^(H*q)) (ρ^q),← swap_power (by norm_num : (0:ℝ) ≤ 1/2),
    ← swap_power hr.le,ENNReal.ofReal_div_of_pos hp,ENNReal.div_eq_inv_mul,mul_assoc,mul_comm (ENNReal.ofReal _)]

theorem budget_bound (hq : 0 < q) (hH : 0 < H) (hr : 0 < ρ) (hv : Measurable v)
    (h : ∀ x z : ℝ, |x-z| ∈ Ioc (0:ℝ) 1 →
      (∫⁻ ω, ENNReal.ofReal |((v ω x : ℝ) - v ω z) / |x-z|^H| ^ q ∂Q) ≤ K) :
    (∫⁻ ω, budget q ρ (v ω) ∂Q) ≤ ∑' m, fee K (ratio q (H*q) ρ) m := by
  have hm (m i) := charge_meas (q:=q) (ρ:=ρ) hv m i
  unfold budget
  rw [lintegral_tsum (fun m => (Finset.measurable_fun_sum _ (fun i _ => hm m i)).aemeasurable)]
  apply tsum_le_tsum
  intro m
  dsimp only
  rw [lintegral_finsetSum _ (fun i _ => hm m i)]
  refine le_trans (Finset.sum_le_sum (fun i _ => charge_bound hq hH hr h m i)) ?_
  have he : (edges m).card = 2*m*2^m := by
    rw [edges,Int.card_Ico,sub_neg_eq_add,← two_mul,← mul_assoc]
    norm_cast
  rw [Finset.sum_const,he,nsmul_eq_mul,fee,mul_pow,← mul_assoc (2*(m:ℝ)),ENNReal.ofReal_mul
    (by positivity : (0:ℝ) ≤ 2*m*2^m)]
  rw [show (2:ℝ)*m*2^m = ↑(2*m*2^m:ℕ) by push_cast; rfl,ENNReal.ofReal_natCast]
  exact le_of_eq (mul_left_comm _ _ _)

end Unified.Regular.Chain

namespace Unified.Regular.Chain
open Unified.Shift Unified.Shift.Endpoint

lemma one_add_power {q : ℝ} (hq : 1 ≤ q) (a : ℝ≥0∞) : a ≤ 1 + a^q := by
  rcases le_total a 1 with h|h
  · exact h.trans le_self_add
  have hh := ENNReal.rpow_le_rpow_of_exponent_le h hq
  rw [ENNReal.rpow_one] at hh
  exact hh.trans le_add_self

private lemma normalize (n : ℕ) {q ρ : ℝ} (hq : 1 ≤ q) (hr : 0 < ρ)
    (v : C(ℝ,ℝ≥0)) (hb : 1 + budget q ρ v ≠ ∞) :
    Controlled ρ (n+1) (fun x => (v x : ℝ) / (1 + budget q ρ v).toReal) := by
  let b := 1 + budget q ρ v
  have hp : 0 < b.toReal := ENNReal.toReal_pos (by unfold b; positivity) hb
  intro m _ i hi
  have hu : charge q ρ m i v ≤ budget q ρ v := by
    unfold budget
    refine le_trans ?_ (le_tsum _ m)
    exact Finset.single_le_sum (f:=fun i => charge q ρ m i v) (fun _ _ => bot_le) hi
  let d := (v (grid m i) : ℝ) - v (grid m (i+1))
  have ha : ENNReal.ofReal |d / ρ^m| ≤ b :=
    (one_add_power hq _).trans (add_le_add_right hu 1)
  have hc := (ENNReal.ofReal_le_iff_le_toReal hb).mp ha
  rw [abs_div,abs_of_pos (pow_pos hr _)] at hc
  rw [← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm]
  exact (div_le_iff₀ (pow_pos hr _)).mp hc

theorem size_le (n : ℕ) {q ζ ρ : ℝ} (hq : 1 ≤ q) (hr : 0 < ρ) (hr' : ρ < 1)
    (hz : 0 < ζ) (he : (1/2:ℝ)^ζ = ρ) (v : C(ℝ,ℝ≥0)) :
    holderSize n ζ v ≤ 1 + (v 0 : ℝ≥0∞)^q +
      (1 + budget q ρ v) * ENNReal.ofReal (factor n ρ) := by
  rw [holderSize]
  refine max_le ((one_add_power hq _).trans le_self_add) (le_trans ?_ le_add_self)
  let b := 1 + budget q ρ v
  have hpos := factor_pos n hr hr'
  by_cases hb : b = ∞
  · change _ ≤ b * _
    rw [hb, ENNReal.top_mul (ENNReal.ofReal_pos.mpr hpos).ne']
    exact le_top
  have hp : 0 < b.toReal := ENNReal.toReal_pos (by unfold b; positivity) hb
  have hm := normalize n hq hr v hb
  have hc : Continuous (fun x => (v x : ℝ) / b.toReal) := by fun_prop
  refine iSup_le fun x => iSup_le fun y => ?_
  change _ ≤ b * _
  rw [← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_mul hp.le]
  apply ENNReal.ofReal_le_ofReal
  by_cases hxy : x.val = y.val
  · rw [hxy,dist_self,zero_div]
    exact mul_nonneg hp.le hpos.le
  have hd := modulus hr hr' hz he hm hc x.property y.property
  rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp] at hd
  rw [NNReal.dist_eq,div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hxy) ζ)]
  exact hd.trans_eq (by ring)

end Unified.Regular.Chain
