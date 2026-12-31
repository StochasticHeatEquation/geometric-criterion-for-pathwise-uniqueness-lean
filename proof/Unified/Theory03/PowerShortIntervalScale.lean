import Unified.Theory08.ZoomScale
import Unified.Theory03.GapOccupied

open MeasureTheory ProbabilityTheory Set SheTheorem
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace Unified.Theory03
open Forward Theory08.ZoomHeat
local notation "FM" => FiniteMeasure ℝ

variable {b k s t R : ℝ}

/-- The normalizing scalar of the pushforward is strictly positive.
The event is pulled back to the full interval of length √b. -/
theorem power_cell_preimage (hb : 0 < b) (k s : ℝ) :
    (fun ν : FM => state ν b k s) ⁻¹' {ν : FM | 0 < ν.toMeasure (Icc 0 1)} =
      {ν : FM | 0 < ν.toMeasure (Icc s (s + Real.sqrt b))} := by
  have hr := Real.sqrt_pos.mpr hb
  have hp := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hb (-k-1/2))
  have he : coord b s ⁻¹' Icc (0:ℝ) 1 = Icc s (s + Real.sqrt b) := by
    ext y
    simp only [mem_preimage, mem_Icc, coord, le_div_iff₀ hr, div_le_iff₀ hr]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  ext ν
  change 0 < (ENNReal.ofReal (b ^ (-k - 1/2)) • ν.toMeasure.map (coord b s)) (Icc 0 1) ↔
    0 < ν.toMeasure (Icc s (s + Real.sqrt b))
  rw [smul_apply, smul_eq_mul,
    Measure.map_apply (show Measurable (coord b s) by unfold coord; fun_prop) measurableSet_Icc, he]
  exact ⟨fun h => pos_iff_ne_zero.mpr fun he => h.ne' (by rw [he, mul_zero]),
    fun h => pos_iff_ne_zero.mpr (mul_ne_zero hp.ne' h.ne')⟩

/-- The left endpoint alone suffices to cover the enlarged unit window
after increasing R by one. No lower bound on the original length. -/
theorem power_enlargement (hb : 0 < b) (hst : s ≤ t) (R : ℝ) :
    Ioo (0-4*R) (1+4*R) ⊆
      coord b s '' (Icc s t + Ioo (-(4*(R+1)*Real.sqrt b)) (4*(R+1)*Real.sqrt b)) := by
  have hr := Real.sqrt_pos.mpr hb
  rintro y ⟨hy,hy'⟩
  refine ⟨s + y * Real.sqrt b, ⟨s,⟨le_rfl,hst⟩,y*Real.sqrt b,?_,rfl⟩,?_⟩
  · constructor
    · rw [← neg_mul]
      exact mul_lt_mul_of_pos_right (by linarith) hr
    exact mul_lt_mul_of_pos_right (by linarith) hr
  rw [coord,add_sub_cancel_left,mul_div_cancel_right₀ _ hr.ne']

theorem power_heat_meas (b : ℝ) (hb : 0 < b) (A : Set ℝ) :
    Measurable (fun x : ℝ => ∫ y in A, heatKernel b (x-y)) := by
  have hm : Measurable (fun p : ℝ × ℝ => heatKernel b (p.1-p.2)) :=
    (continuous_heatKernel hb).measurable.comp (measurable_fst.sub measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict A)).measurable

theorem power_heat_integrable (ξ : FM) (hb : 0 < b) (A : Set ℝ) :
    Integrable (fun x : ℝ => ∫ y in A, heatKernel b (x-y)) ξ.toMeasure := by
  refine (integrable_const (1:ℝ)).mono' (power_heat_meas b hb A).aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => heatKernel_nonneg _ _)]
  exact (setIntegral_le_integral (integrable_heatKernel_sub hb x)
    (ae_of_all _ fun _ => heatKernel_nonneg _ _)).trans_eq (integral_heatKernel_sub hb x)

/-- Compare a unit heat charge with the actual physical heat charge.
The power of b comes only from the mass of the transformed start. -/
theorem power_charge (ξ : FM) (hb : 0 < b) (s k : ℝ) {A B : Set ℝ}
    (ha : MeasurableSet A) (hsub : B ⊆ coord b s '' A) :
    gapPair (state ξ b k s) 1 B ≤ b^(-k-1/2) * gapPair ξ b A := by
  unfold gapPair
  rw [pair ξ hb k s (power_heat_meas 1 one_pos B)]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hb.le _)
  refine integral_mono_of_nonneg
    (ae_of_all _ fun _ => integral_nonneg fun _ => heatKernel_nonneg _ _)
    (power_heat_integrable ξ hb A) ?_
  filter_upwards with x
  have eq : (∫ y in coord b s '' A, heatKernel 1 (coord b s x - y)) =
      ∫ y in A, heatKernel b (x-y) := by
    have h := change_window hb s x ha
    have flip (r z y : ℝ) : heatKernel r (y-z) = heatKernel r (z-y) := by
      rw [← neg_sub z y,heatKernel_neg]
    simp_rw [flip 1 (coord b s x), flip b x] at h
    exact h
  exact (setIntegral_mono_set (integrable_heatKernel_sub one_pos (coord b s x)).integrableOn
    (ae_of_all _ fun _ => heatKernel_nonneg _ _) (Filter.Eventually.of_forall fun _ h => hsub h)).trans_eq eq

#check power_cell_preimage
#print axioms power_cell_preimage
#check power_enlargement
#print axioms power_enlargement
#check power_heat_meas
#print axioms power_heat_meas
#check power_heat_integrable
#print axioms power_heat_integrable
#check power_charge
#print axioms power_charge
end Unified.Theory03
