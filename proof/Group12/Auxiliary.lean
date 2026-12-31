import Group12.Common
import Group12.Price

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical

namespace SHEUnified.Group12
universe v

def otherWeight (D l m : ℝ) (μ : FM) :=
  Unified.Local17.Physical.moment μ D ^ l * (1 + Unified.Local17.Physical.moment μ 1) ^ (-m)

def one_step_family (K : Law) (k D : ℝ) : Prop :=
  ∃ d C M : ℝ, d ∈ Ioo (0:ℝ) 1 ∧ 0 ≤ C ∧ 0 < M ∧
    ∀ l ∈ Icc (1/8:ℝ) (3/4), ∀ m ∈ Icc (6:ℝ) 8,
      let W := otherWeight D l m
      (∀ t ∈ Ioc (0:ℝ) 1, ∀ μ, Integrable W (full K k t μ)) ∧
      (∀ t ∈ Icc d 1, ∀ μ, act (full K k t) W μ ≤ C * W μ) ∧
      ∀ μ, act (full K k d) W μ ≤ d^(3/2:ℝ) * W μ + (region M).indicator (fun _ => C) μ

variable {K : Law} {α γ b ρ : ℝ} {H : FM → ℝ}

/-- Uniform for the entire real rectangle. The drift scale d need not
    be the spectral scale b, and no comparison between these scales is used. -/
theorem auxiliary_prices (actual : actualLaw.{v} K α γ)
    (common : Common K (powerIndex α γ) b ρ H)
    (step : ∀ D : ℝ, 128 ≤ D → one_step_family K (powerIndex α γ) D) :
    ∀ D : ℝ, 128 ≤ D → ∃ B : ℝ, 0 ≤ B ∧
      ∀ l ∈ Icc (1/8:ℝ) (3/4), ∀ m ∈ Icc (6:ℝ) 8,
        ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ,
          readQ K focus (powerIndex α γ) s (otherWeight D l m) μ ≤
            B * s^ρ * (wide μ + otherWeight D l m μ) := by
  classical
  let k := powerIndex α γ
  obtain ⟨hr,mh,_,dom,_,boxes,eig,_⟩ := common
  have sem := ZoomAccess.scaleFromLaw actual (actual_scaling actual)
  intro D hD
  obtain ⟨d,C,M,hd,hc,hm,data⟩ := step D hD
  obtain ⟨a,pa,low⟩ := boxes M hm
  let L := C / a
  have pl : 0 ≤ L := div_nonneg hc pa.le
  have dp := Real.rpow_pos_of_pos hd.1 ρ
  have gap : 0 < d^ρ-d^(3/2:ℝ) := sub_pos.mpr
    (Real.rpow_lt_rpow_of_exponent_gt hd.1 hd.2 (by linarith [hr.2]))
  let B := max (C / d^ρ) (L / (d^ρ-d^(3/2:ℝ)))
  have bp : 0 ≤ B := (div_nonneg hc dp.le).trans (le_max_left _ _)
  refine ⟨B,bp,?_⟩
  intro l hl m hm' s hs μ
  let W := otherWeight D l m
  obtain ⟨wi,short,aff⟩ := data l hl m hm'
  have mw : Measurable W := by
    have z := moment_meas zero_lt_one
    have y := moment_meas (by linarith : 0 < D)
    unfold W otherWeight
    fun_prop
  have wn (ν : FM) : 0 ≤ W ν := by
    have q (t : ℝ) : 0 ≤ Unified.Local17.Physical.moment ν t := integral_nonneg fun _ => heatKernel_nonneg _ _
    exact mul_nonneg (Real.rpow_nonneg (q D) _)
      (Real.rpow_nonneg (add_nonneg zero_le_one (q 1)) _)
  have stepW (ν : FM) :
      act (full K k d) W ν ≤ d^(3/2:ℝ) * W ν + L * H ν := by
    apply (aff ν).trans
    apply add_le_add le_rfl
    by_cases h : ν ∈ region M
    · rw [indicator_of_mem h]
      exact (div_mul_cancel₀ C pa.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left (low ν h) pl)
    rw [indicator_of_notMem h]
    exact mul_nonneg pl (dom ν).1
  let X := fun u => act (full K k u) W μ
  have drift (u : ℝ) (hu : u ∈ Ioc (0:ℝ) 1) :
      X (u*d) ≤ d^(3/2:ℝ) * X u + L * (u^ρ * H μ) := by
    obtain ⟨ii,eq⟩ := Ratio.compose sem wi hu ⟨hd.1,hd.2.le⟩ μ
    have ih : Integrable H (full K k u μ) :=
      (Ratio.wide_int actual u hu μ).mono_nonneg mh.aestronglyMeasurable
        (ae_of_all _ (fun ν => (dom ν).1)) (ae_of_all _ (fun ν => (dom ν).2))
    have first := (wi u hu μ).const_mul (d^(3/2:ℝ))
    have next := ih.const_mul L
    have cmp : act (full K k u) (act (full K k d) W) μ ≤
        ∫ ν, d^(3/2:ℝ) * W ν + L * H ν ∂full K k u μ :=
      integral_mono ii (first.add next) stepW
    have he : (∫ ν, H ν ∂full K k u μ) = u^ρ * H μ :=
      (full_read mh _ _).trans (eig u hu μ)
    rw [eq,integral_add first next,integral_const_mul,integral_const_mul,he] at cmp
    exact cmp
  obtain ⟨n,t,ht,rfl⟩ := Ratio.split_ratio hd hs
  rw [← full_read mw]
  apply (Price.at_all_ratios hd hr hc pl (wn μ) (dom μ).1 X
    (fun u hu => short u hu μ) drift n t ht).trans
  have w := mul_le_mul_of_nonneg_right (show C/d^ρ ≤ B from le_max_left _ _) (wn μ)
  have h := (mul_le_mul_of_nonneg_right (show L/(d^ρ-d^(3/2:ℝ)) ≤ B from le_max_right _ _)
    (dom μ).1).trans (mul_le_mul_of_nonneg_left (dom μ).2 bp)
  exact (mul_le_mul_of_nonneg_left (add_le_add w h) (Real.rpow_nonneg hs.1.le ρ)).trans_eq
    (by ring)

end SHEUnified.Group12
end
#check SHEUnified.Group12.auxiliary_prices
#print axioms SHEUnified.Group12.auxiliary_prices
