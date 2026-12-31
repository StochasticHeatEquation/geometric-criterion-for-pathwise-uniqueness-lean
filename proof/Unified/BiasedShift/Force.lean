import Unified.BiasedShift.Conv

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Topology Unified.Theory15.AfterCut
open SHEClosed.Conditional (Scheme)
namespace Unified.BiasedShift
open Unified.Local16 ClockRoot Window05 ShortInput05
open Unified.Theory15.AfterCut
open SHEG14.SharpWeighted

variable {Ω : Type*} [MeasurableSpace Ω]
  {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
  {X : Paths.Process Ω} {u : Paths.Field Ω}
  {α γ D : ℝ} {δ r s : ℝ≥0} {c : Scheme α}

def capConstant (α γ : ℝ) := ((holderCost α (j α γ)).toReal + 1)*(normC+1)^(j α γ)
def capLevel (α γ : ℝ) (δ : ℝ≥0) (l : ℝ) :=
  capConstant α γ * (δ:ℝ)^(κ α γ) * (1+l)^(j α γ)

theorem capConstant_pos (α γ : ℝ) : 0 < capConstant α γ := by
  unfold capConstant
  exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by linarith [normC_pos]) _)

theorem capLevel_pos {α γ : ℝ} {δ : ℝ≥0} {l : ℝ} (hδ : 0 < δ) (hl : 0 < l) :
    0 < capLevel α γ δ l := by
  unfold capLevel
  exact mul_pos (mul_pos (capConstant_pos _ _) (Real.rpow_pos_of_pos hδ _)) (Real.rpow_pos_of_pos (by linarith) _)

theorem capLevel_dyadic {α γ F δ A : ℝ} (hδ : 0 ≤ δ) :
    capLevel α γ δ.toNNReal (level α γ F δ A) = cap α γ (capConstant α γ) F δ A := by
  simp [capLevel,cap,Real.coe_toNNReal _ hδ]

theorem cap_reaches_forces (h : Range α γ) (hs : 0 < s)
    (hD : 31+(δ:ℝ) ≤ D) (hD' : D ≤ 34) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hu : Paths.PredictableField F.predictable u)
    (ω : Ω) {t : ℝ≥0} (ht : t ≤ δ) {l : ℝ} (hl : 0 < l)
    (N : E 0 δ)
    (hpre : ⇑(initialTerm r hs hD α γ X ω + N) =ᵐ[slab 0 t] weightedField X u r s α γ D ω)
    (hcap : ENNReal.ofReal (capLevel α γ δ l) ≤ accrued α (segmentAmp hs c γ D X u r δ) ω t) :
    l < ‖N‖ := by
  have hholder := segmentAmp_holder (X:=X) (r:=r) h hs c (by linarith : 1+(δ:ℝ) ≤ D) (by linarith) hu ω ht
  have hnorm := convolution_prefix_norm r hs hD hD' hδ' X u ω ht N hpre
  have hnorm' := ENNReal.rpow_le_rpow hnorm (j_pos h).le
  rw [← ENNReal.rpow_mul,show (1/2:ℝ)*j α γ=j α γ/2 by ring] at hnorm'
  have hf := holderCost_finite h
  have hδr : 0 < (δ:ℝ) := hδ
  have hbound := hcap.trans (hholder.trans (mul_le_mul_right hnorm' _))
  rw [ENNReal.ofReal_rpow_of_nonneg (by linarith [normC_pos,norm_nonneg N] : 0 ≤ normC+‖N‖) (j_pos h).le] at hbound
  have heq : (δ:ℝ≥0∞)^(κ α γ) * holderCost α (j α γ) * ENNReal.ofReal ((normC+‖N‖)^(j α γ)) =
      ENNReal.ofReal ((δ:ℝ)^(κ α γ) * (holderCost α (j α γ)).toReal * (normC+‖N‖)^(j α γ)) := by
    rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hδr.le _) ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (Real.rpow_nonneg hδr.le _),ENNReal.ofReal_toReal hf,
      ← ENNReal.ofReal_rpow_of_nonneg hδr.le (κ_pos h).le,ENNReal.ofReal_coe_nnreal]
  rw [heq] at hbound
  have hrhs : 0 ≤ (δ:ℝ)^(κ α γ) * (holderCost α (j α γ)).toReal * (normC+‖N‖)^(j α γ) := by
    have hm := normC_pos
    positivity
  have hreal := (ENNReal.ofReal_le_ofReal_iff hrhs).mp hbound
  by_contra! hNl
  have hsum : normC+‖N‖ ≤ (normC+1)*(1+l) := by nlinarith [mul_pos normC_pos hl]
  have hpow := Real.rpow_le_rpow (by linarith [normC_pos,norm_nonneg N] : 0 ≤ normC+‖N‖) hsum (j_pos h).le
  rw [Real.mul_rpow (by linarith [normC_pos]) (by linarith)] at hpow
  have hle := hreal.trans (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (δ:ℝ)^(κ α γ)*(holderCost α (j α γ)).toReal))
  unfold capLevel capConstant at hle
  have hPP : 0 < (δ:ℝ)^(κ α γ)*(normC+1)^(j α γ)*(1+l)^(j α γ) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hδr _) (Real.rpow_pos_of_pos (by linarith [normC_pos]) _))
      (Real.rpow_pos_of_pos (by linarith) _)
  nlinarith

end Unified.BiasedShift
