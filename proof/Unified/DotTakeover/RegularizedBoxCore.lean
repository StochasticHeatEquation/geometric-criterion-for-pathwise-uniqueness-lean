import Unified.DotTakeover.OrdinaryWindowReal
import Unified.DotTakeover.TruncatedSpectralCore

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.RegularizedBox
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
abbrev FM := FiniteMeasure ℝ

def Z (μ : FM) := HeatStart.evolve μ 1 0
def Y (μ : FM) := HeatStart.evolve μ 128 0
def box (L : ℝ) : Set FM := {μ | L⁻¹ ≤ Z μ ∧ Y μ ≤ L}
def entry (L ε : ℝ) : Set FM := {μ | L⁻¹ < Z μ ∧ Y μ < L-2*ε}
def truncate (μ : FM) (M : ℝ) : FM :=
  ⟨μ.toMeasure.restrict (Icc (-M) M),inferInstance⟩

theorem truncate_le (μ : FM) (M : ℝ) : (truncate μ M).toMeasure ≤ μ.toMeasure :=
  Measure.restrict_le_self

theorem truncate_support (μ : FM) (M : ℝ) : ∀ᵐ y ∂(truncate μ M).toMeasure, y ∈ Icc (-M) M :=
  ae_restrict_mem measurableSet_Icc

theorem gaussian_ratio_tail {t η : ℝ} (ht : 0 < t) (ht' : t < 128) (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ ∀ y : ℝ, M ≤ |y| → heatKernel t y ≤ η*heatKernel 128 y := by
  let C := Real.sqrt 128/Real.sqrt t
  let c := 1/(2*t)-1/256
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : 0 < c := by dsimp [c]; apply sub_pos.mpr; apply (lt_div_iff₀ (show 0 < 2*t by positivity)).mpr; linarith
  let N := max 0 (Real.log (C/η))+1
  have hN : 0 < N := by dsimp [N]; linarith [le_max_left (0:ℝ) (Real.log (C/η))]
  let M := Real.sqrt (N/c)
  have hM : 0 < M := Real.sqrt_pos.mpr (by positivity)
  refine ⟨M,hM,fun y hy => ?_⟩
  have hy2 : N/c ≤ y^2 := by
    have h := pow_le_pow_left₀ hM.le hy 2
    simpa only [M,Real.sq_sqrt (by positivity : 0 ≤ N/c),sq_abs] using h
  have hny : N ≤ c*y^2 := by
    have h := (div_le_iff₀ hc).mp hy2
    simpa [mul_comm] using h
  have hlog : Real.log (C/η) ≤ c*y^2 := (le_trans (le_max_right _ _) (le_add_of_nonneg_right (by norm_num))).trans hny
  have he : Real.exp (-c*y^2) ≤ η/C := by
    rw [← Real.exp_log (show 0 < η/C by positivity)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_div hC.ne' hη.ne'] at hlog
    rw [Real.log_div hη.ne' hC.ne']
    linarith
  have hkernel : heatKernel t y = C*Real.exp (-c*y^2)*heatKernel 128 y := by
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    simp only [heatKernel,ite_eq_left ht,ite_eq_left (show (0:ℝ)<128 by norm_num),
      Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi),← mul_assoc]
    dsimp [C,c]
    have hE : -(y^2)/(2*t) = -(1/(2*t)-1/256)*y^2 + -(y^2)/(2*128) := by ring
    rw [hE,Real.exp_add]
    field_simp
  rw [hkernel]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left he hC.le).trans_eq (by field_simp)) (heatKernel_nonneg _ _)

theorem discarded_read (μ : FM) {t M η : ℝ} (ht : 0 < t) (hη : 0 ≤ η)
    (tail : ∀ y : ℝ, M ≤ |y| → heatKernel t y ≤ η*heatKernel 128 y) :
    HeatStart.evolve μ t 0 - HeatStart.evolve (truncate μ M) t 0 ≤ η*Y μ := by
  let I := Icc (-M) M
  have mI : MeasurableSet I := measurableSet_Icc
  have hi : HeatStart.evolve μ t 0 = HeatStart.evolve (truncate μ M) t 0 +
      ∫ y in Iᶜ, heatKernel t (0-y) ∂μ.toMeasure := by
    unfold HeatStart.evolve truncate
    change (∫ y, heatKernel t (0-y) ∂μ.toMeasure) =
      (∫ y, heatKernel t (0-y) ∂μ.toMeasure.restrict I)+_
    rw [← integral_add_measure (HeatStart.slice_integrable μ ht 0).integrableOn
      (HeatStart.slice_integrable μ ht 0).integrableOn,Measure.restrict_add_restrict_compl mI]
  rw [hi,add_sub_cancel_left]
  have iY := HeatStart.slice_integrable μ (by norm_num : (0:ℝ)<128) 0
  have hc : ∀ᵐ y ∂μ.toMeasure.restrict Iᶜ, heatKernel t (0-y) ≤ η*heatKernel 128 (0-y) := by
    filter_upwards [ae_restrict_mem mI.compl] with y hy
    have habs : M ≤ |y| := by
      apply le_of_not_gt
      intro e
      exact hy ⟨by linarith [neg_abs_le y],by linarith [le_abs_self y]⟩
    exact tail (0-y) (by simpa [abs_neg] using habs)
  calc
    _ ≤ ∫ y in Iᶜ, η*heatKernel 128 (0-y) ∂μ.toMeasure :=
      integral_mono_ae (HeatStart.slice_integrable μ ht 0).integrableOn (iY.const_mul η).integrableOn hc
    _ ≤ ∫ y, η*heatKernel 128 (0-y) ∂μ.toMeasure :=
      integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ fun _ => mul_nonneg hη (heatKernel_nonneg _ _)) (iY.const_mul η)
    _ = _ := by rw [integral_const_mul]; rfl

theorem uniform_truncate {b r L ε k : ℝ} (hb : b ∈ Ioo (0:ℝ) 1)
    (hr : 0 < r) (hL : 0 < L) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ μ ∈ box L, truncate μ M ∈ box (2*L) ∧
      (∀ᵐ y ∂(truncate μ M).toMeasure, y ∈ Icc (-M) M) ∧
      b^(-k)*(HeatStart.evolve μ (1+127*b) 0-
        HeatStart.evolve (truncate μ M) (1+127*b) 0) ≤ 4*ε*b^r := by
  have hbp : 0 < b := hb.1
  let η₁ := 1/(2*L^2)
  let η₂ := (4*ε*b^r)/(b^(-k)*L)
  have hη₁ : 0 < η₁ := by dsimp [η₁]; positivity
  have hη₂ : 0 < η₂ := by dsimp [η₂]; positivity
  have ht : 0 < 1+127*b := by linarith [hb.1]
  have ht' : 1+127*b < 128 := by linarith [hb.2]
  obtain ⟨M₁,hM₁,h₁⟩ := gaussian_ratio_tail (by norm_num : (0:ℝ)<1) (by norm_num) hη₁
  obtain ⟨M₂,hM₂,h₂⟩ := gaussian_ratio_tail ht ht' hη₂
  let M := max M₁ M₂
  refine ⟨M,hM₁.trans_le (le_max_left _ _),fun μ hμ => ⟨?_,truncate_support _ _,?_⟩⟩
  have hY : Y μ ≤ L := hμ.2
  have hZ : L⁻¹ ≤ Z μ := hμ.1
  · have he := discarded_read μ (M:=M) (by norm_num : (0:ℝ)<1) hη₁.le
      (fun y hy => h₁ y ((le_max_left _ _).trans hy))
    change Z μ-Z (truncate μ M) ≤ η₁*Y μ at he
    have hscale : η₁*L = (2*L)⁻¹ := by dsimp [η₁]; field_simp <;> ring
    have hZ' : (2*L)⁻¹ ≤ Z (truncate μ M) := by
      have h := (he.trans (mul_le_mul_of_nonneg_left hY hη₁.le))
      rw [hscale] at h
      have hL' : L⁻¹ = 2*(2*L)⁻¹ := by field_simp
      linarith only [h,hZ,hL']
    exact ⟨hZ',(HeatStart.mono _ (truncate_le μ M) (by norm_num) 0).trans (hμ.2.trans (by linarith))⟩
  · have he := discarded_read μ (M:=M) ht hη₂.le (fun y hy => h₂ y ((le_max_right _ _).trans hy))
    calc _ ≤ b^(-k)*(η₂*Y μ) := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hb.1.le _)
         _ ≤ b^(-k)*(η₂*L) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ.2 hη₂.le) (Real.rpow_nonneg hb.1.le _)
         _ = _ := by dsimp [η₂]; field_simp [ne_of_gt (Real.rpow_pos_of_pos hb.1 (-k)),hL.ne']

end Unified.DotTakeover.RegularizedBox
#print axioms Unified.DotTakeover.RegularizedBox.gaussian_ratio_tail
#print axioms Unified.DotTakeover.RegularizedBox.discarded_read
#print axioms Unified.DotTakeover.RegularizedBox.uniform_truncate
