import Unified.Theory11.SpectralCover

/-! The full weight is definitionally the zero restoration of Local17.Physical.V. -/
noncomputable section
open MeasureTheory Set SheTheorem
namespace Unified.Theory11.SpectralCover

abbrev FM := FiniteMeasure ℝ

def translated (x : ℝ) : FM := ⟨Measure.dirac (-x),inferInstance⟩

lemma translated_ne (x : ℝ) : translated x ≠ 0 := by
  intro he
  have h : Measure.dirac (-x) = 0 := congrArg (fun μ : FM => μ.toMeasure) he
  simpa using congrArg (fun m : Measure ℝ => m univ) h

def nonzeroWeight (μ : {μ : FM // μ ≠ 0}) : ℝ :=
  (∫ z, heatKernel 128 z ∂(μ.val : Measure ℝ)) ^ (1/4 : ℝ) /
    (1 + ∫ z, heatKernel 1 z ∂(μ.val : Measure ℝ)) ^ 8

def fullWeight (μ : FM) : ℝ := by
  classical
  exact if h : μ ≠ 0 then nonzeroWeight ⟨μ,h⟩ else 0

lemma full_zero : fullWeight 0 = 0 := by simp [fullWeight]

lemma translated_formula (x : ℝ) :
    fullWeight (translated x) = heatKernel 128 x ^ (1/4 : ℝ) / (1 + heatKernel 1 x)^8 := by
  rw [fullWeight,dite_eq_left (translated_ne x)]
  change (∫ z, heatKernel 128 z ∂Measure.dirac (-x)) ^ (1/4 : ℝ) /
    (1 + ∫ z, heatKernel 1 z ∂Measure.dirac (-x)) ^ 8 = _
  simp only [integral_dirac,heatKernel_neg]

lemma weight_top_pos : 0 < heatKernel 128 0 ^ (1/4 : ℝ) :=
  Real.rpow_pos_of_pos (heatKernel_pos (by norm_num) _) _

theorem translated_weight (x : ℝ) :
    fullWeight (translated x) ≤ heatKernel 128 0 ^ (1/4 : ℝ) := by
  rw [translated_formula]
  exact (div_le_self (Real.rpow_nonneg (heatKernel_nonneg _ _) _)
    (one_le_pow₀ (le_add_of_nonneg_right (heatKernel_nonneg _ _)))).trans
    (Real.rpow_le_rpow (heatKernel_nonneg _ _) (heatKernel_le_at_zero (by norm_num) x)
      (by norm_num))

def start (b : ℝ) (n : ℕ) (i : Fin (number b n)) := translated (center b n i)

theorem weights (b : ℝ) (n : ℕ) (i : Fin (number b n)) :
    fullWeight (start b n i) ≤ heatKernel 128 0 ^ (1/4 : ℝ) :=
  translated_weight _

theorem num_common {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) (C : ℝ) (n : ℕ) :
    (number b n : ℝ) ≤ max 4 C * (b ^ (1/2 : ℝ))⁻¹ ^ n :=
  (num hb n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (pow_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hb.1.le _)) n))

theorem event_common {C r q : ℝ} (hc : 0 < C) (hq : 0 ≤ q) (he : q ≤ C * r) :
    q ≤ max 4 C * r := by
  have hr : 0 ≤ r := nonneg_of_mul_nonneg_right (hq.trans he) hc
  exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr)

end Unified.Theory11.SpectralCover

#check Unified.Theory11.SpectralCover.FM
#print axioms Unified.Theory11.SpectralCover.FM
#check Unified.Theory11.SpectralCover.translated
#print axioms Unified.Theory11.SpectralCover.translated
#check Unified.Theory11.SpectralCover.translated_ne
#print axioms Unified.Theory11.SpectralCover.translated_ne
#check Unified.Theory11.SpectralCover.nonzeroWeight
#print axioms Unified.Theory11.SpectralCover.nonzeroWeight
#check Unified.Theory11.SpectralCover.fullWeight
#print axioms Unified.Theory11.SpectralCover.fullWeight
#check Unified.Theory11.SpectralCover.full_zero
#print axioms Unified.Theory11.SpectralCover.full_zero
#check Unified.Theory11.SpectralCover.translated_formula
#print axioms Unified.Theory11.SpectralCover.translated_formula
#check Unified.Theory11.SpectralCover.weight_top_pos
#print axioms Unified.Theory11.SpectralCover.weight_top_pos
#check Unified.Theory11.SpectralCover.translated_weight
#print axioms Unified.Theory11.SpectralCover.translated_weight
#check Unified.Theory11.SpectralCover.start
#print axioms Unified.Theory11.SpectralCover.start
#check Unified.Theory11.SpectralCover.weights
#print axioms Unified.Theory11.SpectralCover.weights
#check Unified.Theory11.SpectralCover.num_common
#print axioms Unified.Theory11.SpectralCover.num_common
#check Unified.Theory11.SpectralCover.event_common
#print axioms Unified.Theory11.SpectralCover.event_common
