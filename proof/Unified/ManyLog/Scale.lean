import Unified.ManyLog.Project
import SignedIdentity

/-! Deterministic normalization of the retained gap. -/
noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal
namespace Unified.ManyLog
open Unified.Local17.Physical
universe u₁

theorem focus_heat (μ : FiniteMeasure ℝ) {u H : ℝ} (hu : 0 < u) (hH : 0 < H)
    (k x : ℝ) :
    heat (focus u k x μ) H 0 = heat μ (H*u) x / u^k := by
  have hz := CriticalGeometry.heatZoom μ hu hH k x 0
  rw [mul_zero,add_zero,Real.rpow_neg hu.le,inv_mul_eq_div,mul_comm u H] at hz
  exact hz

theorem focus_cut (μ : FiniteMeasure ℝ) {u : ℝ} (hu : 0 < u) (k x : ℝ) :
    let ν := focus u k x (μ.restrict (Ioo (x-Real.sqrt u) (x+Real.sqrt u)))
    ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0 ∧
      (ν.mass:ℝ) = ball μ x (Real.sqrt u) / u^(k+1/2) := by
  intro ν
  let B := Ioo (x-Real.sqrt u) (x+Real.sqrt u)
  let z := fun y : ℝ => (y-x)/Real.sqrt u
  have hm : Measurable z := by unfold z; fun_prop
  have hν (A : Set ℝ) (hA : MeasurableSet A) : ν.toMeasure A =
      ENNReal.ofReal (u^(-k-1/2)) * μ.toMeasure ((z ⁻¹' A) ∩ B) := by
    change (ENNReal.ofReal (u^(-k-1/2)) • ((μ.restrict B).toMeasure.map z)) A = _
    rw [smul_apply,smul_eq_mul,Measure.map_apply hm hA,
      FiniteMeasure.restrict_apply_measure _ _ (hm hA)]
  constructor
  · have he : (z ⁻¹' (Icc (-1:ℝ) 1)ᶜ) ∩ B = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro y hy
      have h₁ := hy.2.1
      have h₂ := hy.2.2
      have hs := Real.sqrt_pos.mpr hu
      apply hy.1
      change (y-x)/Real.sqrt u ∈ Icc (-1:ℝ) 1
      exact ⟨(le_div_iff₀ hs).mpr (by linarith),(div_le_iff₀ hs).mpr (by linarith)⟩
    rw [hν _ measurableSet_Icc.compl,he,measure_empty,mul_zero]
  · have e := congrArg ENNReal.toReal (hν univ MeasurableSet.univ)
    rw [← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal, preimage_univ,univ_inter,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      show -k-1/2 = -(k+1/2) by ring, Real.rpow_neg hu.le,inv_mul_eq_div] at e
    exact e

end Unified.ManyLog
