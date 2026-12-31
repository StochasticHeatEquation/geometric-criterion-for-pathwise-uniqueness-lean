import Unified.Laplace30.OrderJumpPath

/-! The jump loss, after the exponential damping, has a bounded
compensator for each fixed test, even at a zero test coordinate. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open Unified.Theory14 Unified.Theory14.Dual SHEUnified.R3
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.DualOrder.Lattice
set_option maxHeartbeats 380000
variable {D : Finset ℤ} {Ω : Type} {L : Model D} {x w : Profile} {i : ↥D}

def markLoss (L : Model D) (x : Profile) (i : ↥D) :=
  ∫ z, (1 - exp (-(x i.val * z))) ∂K L

def charge (L : Model D) (x : Profile) (i : ↥D) (w : Profile) :=
  (Theory13.laplace D L.l x w * markLoss L x i) *
    (L.l * L.e i.val * w i.val ^ L.α)

theorem mark_nn (hx : x ∈ cone D) {z : ℝ} (hz : 0 ≤ z) (i : ↥D) :
    0 ≤ 1 - exp (-(x i.val * z)) :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (hx i.val i.property) hz)))

theorem mark_loss_int (L : Model D) (hx : x ∈ cone D) (i : ↥D) :
    Integrable (fun z => 1 - exp (-(x i.val * z))) (K L) := by
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [ae_restrict_mem (μ:=L.κ) (measurableSet_Ici (a:=L.ε))] with z hz
  rw [Real.norm_of_nonneg (mark_nn hx (L.hε.le.trans hz) i)]
  exact sub_le_self _ (exp_pos _).le

theorem mark_loss_nn (L : Model D) (hx : x ∈ cone D) (i : ↥D) :
    0 ≤ markLoss L x i := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ:=L.κ) (measurableSet_Ici (a:=L.ε))] with z hz
  exact mark_nn hx (L.hε.le.trans hz) i

theorem intensity_nn (L : Model D) (hw : w ∈ cone D) (i : ↥D) :
    0 ≤ L.l * L.e i.val * w i.val ^ L.α := by
  have he : 0 ≤ L.e i.val := by rcases L.binary i.val i.property with e | e <;> simp [e]
  exact mul_nonneg (mul_nonneg L.hl.le he) (rpow_nonneg (hw i.val i.property) _)

theorem charge_nn (L : Model D) (hx : x ∈ cone D) (hw : w ∈ cone D) (i : ↥D) :
    0 ≤ charge L x i w :=
  mul_nonneg (mul_nonneg (exp_pos _).le (mark_loss_nn L hx i)) (intensity_nn L hw i)

theorem charge_meas (L : Model D) (x : Profile) (i : ↥D) :
    Measurable (charge L x i) := by
  unfold charge Theory13.laplace
  fun_prop

theorem charge_bound (L : Model D) (hx : x ∈ cone D) (i : ↥D) :
    ∃ b : ℝ, ∀ w ∈ cone D, ‖charge L x i w‖ ≤ b := by
  rcases (hx i.val i.property).eq_or_lt with h|h
  · exact ⟨0,fun _ _ => by simp [charge,markLoss,← h]⟩
  obtain ⟨b,_,hb⟩ := power_exp_bound (mul_pos L.hl h) (zero_lt_one.trans L.hα)
  refine ⟨b * (markLoss L x i * (L.l * L.e i.val)),?_⟩
  intro w hw
  have hi := hw i.val i.property
  have he : 0 ≤ L.e i.val := by rcases L.binary i.val i.property with e | e <;> simp [e]
  have hh : Theory13.laplace D L.l x w ≤ exp (-(L.l * x i.val) * w i.val) := by
    unfold Theory13.laplace
    rw [Real.exp_le_exp,neg_mul,mul_assoc]
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f:=fun j => x j * w j)
        (fun _ hj => mul_nonneg (hx _ hj) (hw _ hj)) i.property) L.hl.le)
  rw [Real.norm_of_nonneg (charge_nn L hx hw i)]
  calc
    _ = (w i.val ^ L.α * Theory13.laplace D L.l x w) *
        (markLoss L x i * (L.l * L.e i.val)) := by unfold charge; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hh (rpow_nonneg hi _)).trans (hb _ hi))
        (mul_nonneg (mark_loss_nn L hx i) (mul_nonneg L.hl.le he))

theorem charge_integral (L : Model D) (hx : x ∈ cone D) (_hw : w ∈ cone D) (i : ↥D) :
    (∫⁻ z, ENNReal.ofReal (decrease L x w i z) *
      ENNReal.ofReal (L.l * L.e i.val * w i.val ^ L.α) ∂K L) =
      ENNReal.ofReal (charge L x i w) := by
  have mi : Integrable (decrease L x w i) (K L) :=
    (mark_loss_int L hx i).const_mul _
  have nn : ∀ᵐ z ∂K L, 0 ≤ decrease L x w i z := by
    filter_upwards [ae_restrict_mem (μ:=L.κ) (measurableSet_Ici (a:=L.ε))] with z hz
    exact mul_nonneg (exp_pos _).le (mark_nn hx (L.hε.le.trans hz) i)
  have mm : Measurable (decrease L x w i) := by unfold decrease; fun_prop
  rw [lintegral_mul_const _ mm.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal mi nn]
  unfold decrease charge markLoss
  rw [integral_const_mul]
  symm
  apply ENNReal.ofReal_mul
  exact mul_nonneg (exp_pos _).le (mark_loss_nn L hx i)

theorem flow_action (L : Model D) {ξ γ : ℝ}
    (hr : Theory13.DC30.Represents L.κ ξ γ L.α) (hx : x ∈ cone D) (w : Profile) :
    flowRate L x w =
      Theory13.action D L.l L.α L.e (Theory13.truncated L.κ L.ε) x w +
        ∑ i : ↥D, charge L x i w := by
  rw [Theory13.DC30.action_rate,Theory13.DC30.dual_rate L.hε hr hx]
  let H := Theory13.laplace D L.l x w
  let A (j : ℤ) := L.l * L.e j * (w j)^L.α *
    (∫ z in Ici L.ε, Real.exp (-(x j*z)) - 1 ∂L.κ)
  have hc : (∑ i : ↥D, charge L x i w) = -H * ∑ j ∈ D, A j := by
    rw [← Finset.sum_attach D A,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have eq : markLoss L x i = -(∫ z in Ici L.ε, exp (-(x i.val * z)) - 1 ∂L.κ) := by
      rw [← integral_neg]
      simp only [neg_sub]
      rfl
    rw [charge,eq]
    unfold H A
    ring
  rw [hc]
  change H * (-(L.l * ∑ j ∈ D, x j * rawDrift L w j)) =
    H * (-(L.l * ∑ j ∈ D, x j * rawDrift L w j) + ∑ j ∈ D, A j) + -H * ∑ j ∈ D, A j
  ring

end Unified.Laplace30.DualOrder.Lattice
