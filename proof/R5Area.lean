import R5RawWhite
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open Unified.Gaussian Unified.Mild DotCMCompact.SignedMild
open SHEUnified.Group11.Source (Z)
variable {ξ : ℝ} {φ : ℝ → ℝ}

theorem white_source_integral {v : Ω × SHEUnified.Group11.Source.Z → ℝ} (mv : Measurable v)
    (hv : ∀ p, 0 ≤ v p) (hξ : 0 ≤ ξ) (hg : 0 ≤ γ)
    (ω : Ω) (hfin : IsFiniteMeasure (whiteCharge ξ γ mv ω))
    (t : ℝ≥0) (hf : IsTest φ) :
    sourceTest (finiteVersion (whiteCharge ξ γ mv)) (block 0 t φ) ω =
      ∫ p in normalized, (4 * Gate.active ξ γ (v (ω,stamp p))) * block 0 t φ (stamp p) := by
  have hv' : Measurable (fun z => v (ω,z)) := mv.comp measurable_prodMk_left
  let ρ := fun z => ENNReal.ofReal (4 * Gate.active ξ γ (v (ω,z)))
  have mρ : Measurable ρ := by unfold ρ Gate.active; fun_prop
  have hρ : ∀ᵐ z ∂area, ρ z < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hφ : Measurable (block 0 t φ) := by
    have e : block 0 t φ = (Prod.fst ⁻¹' Ioc 0 t).indicator (fun z => φ z.2) := by
      funext z
      simp [block,indicator]
    rw [e]
    exact (hf.1.continuous.measurable.comp measurable_snd).indicator
      (measurable_fst measurableSet_Ioc)
  have he : (finiteVersion (whiteCharge ξ γ mv) ω).toMeasure = area.withDensity ρ := by
    change _ = whiteCharge ξ γ mv ω
    simp [finiteVersion,measure_lt_top]
  rw [sourceTest,he,integral_withDensity_eq_integral_toReal_smul mρ hρ]
  have mψ : Measurable (fun z => (ρ z).toReal • block 0 t φ z) := mρ.ennreal_toReal.smul hφ
  rw [area,integral_map stamp_meas.aemeasurable mψ.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with p
  have ha : 0 ≤ Gate.active ξ γ (v (ω,stamp p)) :=
    sub_nonneg.mpr (Real.rpow_le_rpow hξ (le_add_of_nonneg_left (hv _)) hg)
  unfold ρ
  rw [smul_eq_mul,ENNReal.toReal_ofReal (by positivity)]

end DotCM.Fields
#check @DotCM.Fields.white_source_integral
#print axioms DotCM.Fields.white_source_integral
