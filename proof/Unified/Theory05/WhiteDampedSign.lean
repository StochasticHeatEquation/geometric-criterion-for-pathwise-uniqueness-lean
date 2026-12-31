import Unified.Theory05.WhiteDampedSource

noncomputable section
namespace Theory05.Walsh.Shift
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Unified.Conv
open scoped NNReal ENNReal InnerProductSpace BoundedContinuousFunction
open Unified.Local16
namespace Damped

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} {F : Filtration ℝ≥0 m}
  {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
  {A : ℝ →ᵇ ℝ} {γ N r : ℝ} {δ T : ℝ≥0}

open _root_.Theory05.Walsh.Shift.Convolution

def rate (A : ℝ →ᵇ ℝ) (T : ℝ≥0) : ℝ := ‖A‖ / (T:ℝ)

theorem rate_nonneg (A : ℝ →ᵇ ℝ) (T : ℝ≥0) : 0 ≤ rate A T :=
  div_nonneg (norm_nonneg _) T.2

omit m in
theorem force_le (A : ℝ →ᵇ ℝ) (u : Paths.Field Ω) (N : ℝ) (T : ℝ≥0)
    (ω : Ω) (q : ℝ × ℝ) : force A u N T T ω q ≤ rate A T * field T u ω q := by
  by_cases h : q.1 ∈ Ioc (0:ℝ) (T:ℝ)
  · rw [field,indicator_of_mem (show q ∈ Prod.fst ⁻¹' Ioc (0:ℝ) (T:ℝ) from h)]
    have hx : 0 ≤ (u q.1.toNNReal ω q.2 : ℝ) := (u q.1.toNNReal ω q.2).2
    unfold force
    split
    · have ha : A q.2 ≤ ‖A‖ := (le_abs_self _).trans (A.norm_coe_le_norm q.2)
      rw [rate,mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha T.2) hx
    exact mul_nonneg (rate_nonneg A T) hx
  simp [force,field,h]

theorem nonpos (hT : (T:ℝ) ≤ 1) (hr : 0 ≤ r) (U G : Space)
    (hb : ∀ᵐ q ∂volume, G q ≤ r * U q) :
    ∀ᵐ p ∂volume, Volterra.op hT (Volterra.discount hr (G - r • U)) p ≤ 0 := by
  filter_upwards [Volterra.op_ae hT (Volterra.discount hr (G - r • U))] with p hp
  rw [hp,Volterra.act]
  apply integral_nonpos_of_ae
  filter_upwards [Volterra.discount_ae hr (G - r • U),Lp.coeFn_sub G (r • U),
    Lp.coeFn_smul r U,hb] with q hd hs hm hq
  rw [hd,hs,Pi.sub_apply,hm,Pi.smul_apply,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (Volterra.nn T p q)
    (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hq))

theorem rearrange (hT : (T:ℝ) ≤ 1) (hr : 0 ≤ r) (U J G : Space)
    (h : U = init T μ + J + Volterra.op hT G)
    (he : Volterra.transport hT hr (Volterra.op hT G) =
      Volterra.op hT (Volterra.discount hr G)) :
    Volterra.discount hr U = init T μ + Volterra.transport hT hr J +
      Volterra.op hT (Volterra.discount hr (G - r • U)) := by
  have h' := congrArg (Volterra.transport hT hr) h
  rw [map_add,map_add,Volterra.transport_init,he] at h'
  change Volterra.discount hr U + r • Volterra.op hT (Volterra.discount hr U) = _ at h'
  rw [map_sub,map_smul,map_sub,map_smul,← add_sub_assoc,← h',add_sub_cancel_right]

end Damped
end Theory05.Walsh.Shift
