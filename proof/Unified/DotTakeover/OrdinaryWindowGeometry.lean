import Unified.DotTakeover.ClosedWindowTransferCore
import Unified.DotTakeover.G23Window
import Mathlib.MeasureTheory.Measure.Prokhorov

/- Original unbounded-start ordinary-window truncation: exact physical heat tails,
neighbor exception, and compact truncation family. No bound on original mass. -/
noncomputable section
open MeasureTheory Set Filter TopologicalSpace SheTheorem Unified
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.OrdinaryWindow
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
abbrev FM := FiniteMeasure ℝ

def cutRadius (H R : ℝ) := R^2 * Real.sqrt H
def nearShift (H R : ℝ) := Real.sqrt H/R
def cut (μ : FM) (H R x : ℝ) : FM :=
  ⟨μ.toMeasure.restrict (Icc (x-cutRadius H R) (x+cutRadius H R)),inferInstance⟩

theorem cut_le (μ : FM) (H R x : ℝ) : (cut μ H R x).toMeasure ≤ μ.toMeasure :=
  Measure.restrict_le_self

theorem kernel_far_right {H R z : ℝ} (hH : 0 < H) (hR : 1 ≤ R)
    (hz : z ≤ -cutRadius H R) :
    heatKernel H z ≤ Real.exp (-R+1/2) * heatKernel H (z+nearShift H R) := by
  let δ := nearShift H R
  have hroot := Real.sqrt_pos.mpr hH
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hd : 0 < δ := by unfold δ nearShift; positivity
  have hm : δ * cutRadius H R = R*H := by
    unfold δ nearShift cutRadius
    field_simp [hr.ne']; rw [Real.sq_sqrt hH.le]
  have hd' : δ ≤ Real.sqrt H := by unfold δ nearShift; exact div_le_self hroot.le hR
  have hd2 : δ^2 ≤ H := by
    simpa only [Real.sq_sqrt hH.le] using pow_le_pow_left₀ hd.le hd' 2
  have hzδ := mul_le_mul_of_nonneg_left hz hd.le
  rw [mul_neg,hm] at hzδ
  have hexp : -z^2/(2*H) ≤ (-R+1/2) + -(z+δ)^2/(2*H) := by
    field_simp [hH.ne']; nlinarith only [hzδ,hd2]
  change heatKernel H z ≤ Real.exp (-R+1/2) * heatKernel H (z+δ)
  rw [heatKernel,if_pos hH,heatKernel,if_pos hH]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)).trans_eq ?_
  rw [Real.exp_add]; ring

theorem kernel_far_left {H R z : ℝ} (hH : 0 < H) (hR : 1 ≤ R)
    (hz : cutRadius H R ≤ z) :
    heatKernel H z ≤ Real.exp (-R+1/2) * heatKernel H (z-nearShift H R) := by
  have q := kernel_far_right hH hR (z:=-z) (neg_le_neg hz)
  rw [heatKernel_neg,show -z+nearShift H R = -(z-nearShift H R) by ring,heatKernel_neg] at q
  exact q

theorem discarded_heat (μ : FM) {H R x B : ℝ} (hH : 0 < H) (hR : 1 ≤ R)
    (hl : HeatStart.evolve μ H (x-nearShift H R) ≤ 2*B)
    (hr : HeatStart.evolve μ H (x+nearShift H R) ≤ 2*B) :
    HeatStart.evolve μ H x - HeatStart.evolve (cut μ H R x) H x ≤ 4*B*Real.exp (-R+1/2) := by
  let A := Icc (x-cutRadius H R) (x+cutRadius H R)
  have hA : MeasurableSet A := measurableSet_Icc
  have ei : HeatStart.evolve μ H x = HeatStart.evolve (cut μ H R x) H x +
      ∫ y in Aᶜ, heatKernel H (x-y) ∂μ.toMeasure := by
    unfold HeatStart.evolve cut
    change (∫ y, heatKernel H (x-y) ∂μ.toMeasure) =
      (∫ y, heatKernel H (x-y) ∂μ.toMeasure.restrict A) + _
    rw [← integral_add_measure (HeatStart.slice_integrable μ hH x).integrableOn
      (HeatStart.slice_integrable μ hH x).integrableOn,Measure.restrict_add_restrict_compl hA]
  rw [ei,add_sub_cancel_left]
  let d := Real.exp (-R+1/2)
  have i₁ := HeatStart.slice_integrable μ hH (x-nearShift H R)
  have i₂ := HeatStart.slice_integrable μ hH (x+nearShift H R)
  have cmp : ∀ᵐ y ∂μ.toMeasure.restrict Aᶜ,
      heatKernel H (x-y) ≤ d * (heatKernel H (x-nearShift H R-y) + heatKernel H (x+nearShift H R-y)) := by
    filter_upwards [ae_restrict_mem hA.compl] with y hy
    have hnot : y ∉ A := hy
    rcases not_and_or.mp (show ¬(x-cutRadius H R ≤ y ∧ y ≤ x+cutRadius H R) from hnot) with a|a
    · have hz : cutRadius H R ≤ x-y := by linarith [lt_of_not_ge a]
      have e := kernel_far_left hH hR hz
      rw [show x-y-nearShift H R = x-nearShift H R-y by ring] at e
      exact e.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (heatKernel_nonneg _ _)) (by positivity))
    · have hz : x-y ≤ -cutRadius H R := by linarith [lt_of_not_ge a]
      have e := kernel_far_right hH hR hz
      rw [show x-y+nearShift H R = x+nearShift H R-y by ring] at e
      exact e.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (heatKernel_nonneg _ _)) (by positivity))
  calc
    _ ≤ ∫ y in Aᶜ, d * (heatKernel H (x-nearShift H R-y)+heatKernel H (x+nearShift H R-y)) ∂μ.toMeasure :=
      integral_mono_ae (HeatStart.slice_integrable μ hH x).integrableOn ((i₁.add i₂).const_mul d).integrableOn cmp
    _ ≤ ∫ y, d * (heatKernel H (x-nearShift H R-y)+heatKernel H (x+nearShift H R-y)) ∂μ.toMeasure :=
      integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => mul_nonneg (by unfold d; positivity)
        (add_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _))) ((i₁.add i₂).const_mul d)
    _ = d * (HeatStart.evolve μ H (x-nearShift H R)+HeatStart.evolve μ H (x+nearShift H R)) := by
      rw [integral_const_mul,integral_add i₁ i₂]; rfl
    _ ≤ 4*B*Real.exp (-R+1/2) := by
      calc _ ≤ d * (2*B+2*B) := mul_le_mul_of_nonneg_left (add_le_add hl hr) (by unfold d; positivity)
           _ = _ := by unfold d; ring

theorem cut_mass (μ : FM) {H R x B : ℝ} (hH : 0 < H) (hR : 1 ≤ R)
    (hB : HeatStart.evolve μ H x ≤ B) :
    ((cut μ H R x).mass : ℝ) ≤ B / heatKernel H (cutRadius H R) := by
  let A := Icc (x-cutRadius H R) (x+cutRadius H R)
  have hcut : (cut μ H R x).toMeasure = μ.toMeasure.restrict A := rfl
  have hzpos := heatKernel_pos hH (cutRadius H R)
  have p : 0 ≤ cutRadius H R := by unfold cutRadius; positivity
  have h : ∀ᵐ y ∂(cut μ H R x).toMeasure, heatKernel H (cutRadius H R) ≤ heatKernel H (x-y) := by
    rw [hcut]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have habs : |x-y| ≤ cutRadius H R := abs_le.mpr ⟨by linarith [hy.2],by linarith [hy.1]⟩
    have hsq := pow_le_pow_left₀ (abs_nonneg (x-y)) habs 2
    rw [sq_abs] at hsq
    rw [heatKernel,if_pos hH,heatKernel,if_pos hH]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity))) (by positivity)
  apply (le_div_iff₀ hzpos).mpr
  have he := integral_mono_ae (integrable_const (heatKernel H (cutRadius H R)))
    (HeatStart.slice_integrable (cut μ H R x) hH x) h
  rw [integral_const,Measure.real,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal,smul_eq_mul] at he
  exact he.trans ((HeatStart.mono (cut μ H R x) (cut_le μ H R x) hH x).trans hB)

theorem compact_cut_family {H R B : ℝ} (hH : 0 < H) (hR : 1 ≤ R) :
    ∃ K : Set (ℝ × FM), IsCompact K ∧ ∀ (μ : FM) (x : ℝ), x ∈ Icc (-2:ℝ) 2 →
      HeatStart.evolve μ H x ≤ B → (x,cut μ H R x) ∈ K := by
  let L := 2+cutRadius H R
  let M := (B/heatKernel H (cutRadius H R)).toNNReal
  let K := Icc (-2:ℝ) 2 ×ˢ {ν : FM | ν.mass ≤ M ∧ ν (Icc (-L) L)ᶜ = 0}
  refine ⟨K,isCompact_Icc.prod (isCompact_setOfPred_finiteMeasure_le_of_isCompact M isCompact_Icc),?_⟩
  intro μ x hx hB
  refine ⟨hx,?_,?_⟩
  · simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal (cut_mass μ hH hR hB)
  · apply (FiniteMeasure.null_iff_toMeasure_null _ _).mpr
    change (μ.toMeasure.restrict (Icc (x-cutRadius H R) (x+cutRadius H R))) (Icc (-L) L)ᶜ = 0
    rw [Measure.restrict_apply measurableSet_Icc.compl]
    have he : (Icc (-L) L)ᶜ ∩ Icc (x-cutRadius H R) (x+cutRadius H R) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hy.1 ⟨by dsimp [L]; linarith [hy.2.1,hx.1],by dsimp [L]; linarith [hy.2.2,hx.2]⟩
    rw [he,measure_empty]

def exceptional (μ : FM) (H R B : ℝ) : Set ℝ :=
  {x | x ∈ Icc (-2:ℝ) 2 ∧ HeatStart.evolve μ H x ≤ B ∧
    (2*B < HeatStart.evolve μ H (x-nearShift H R) ∨ 2*B < HeatStart.evolve μ H (x+nearShift H R))}

theorem neighbor_exception (μ : FM) {H R B : ℝ} (hH : 0 < H) (hH' : H ≤ 1) (hR : 1 ≤ R) :
    volume (exceptional μ H R B) ≤ ENNReal.ofReal (20/R) :=
  G23.Window.neighbor_window_exception μ.toMeasure hH hH' hR

end Unified.DotTakeover.OrdinaryWindow
#print axioms Unified.DotTakeover.OrdinaryWindow.discarded_heat
#print axioms Unified.DotTakeover.OrdinaryWindow.compact_cut_family
#print axioms Unified.DotTakeover.OrdinaryWindow.neighbor_exception
