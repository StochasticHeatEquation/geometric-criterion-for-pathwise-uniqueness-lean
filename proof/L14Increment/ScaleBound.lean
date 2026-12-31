import L14Increment.Rows
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

open Tight Local17.Physical PathSpace
variable {i : Option Stable.Index} {δ : FiniteMeasure ℝ}
    {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}


theorem Band.white_scale_bound (a : Stable.Index) (hk : 1 < k) :
    Limit.ScaleBound a (Limit.weight (Band.white a hk).layer) 2 2 := by
  intro x
  let J := white a hk
  have m : Measurable (fun z => (J.layer.tag z)^2) := J.layer.borel.pow_const 2
  have h : Integrable (fun z => (J.layer.tag z)^2) J.measure := by
    refine (integrable_const (μ:=J.measure) ((k:ℝ)^2)).mono_nonneg m.aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _) ?_
    filter_upwards [ae_restrict_mem J.layer.measurable] with z hz
    exact pow_le_pow_left₀ (J.layer.limits z hz).1 (J.layer.limits z hz).2 _
  have var : (∫⁻ z, ‖J.layer.tag z‖ₑ^2 ∂J.measure) = 2 := by
    have e : (∫ z, J.layer.tag z ^ 2 ∂J.measure) = 2 := white_second a hk
    have q := ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ => sq_nonneg _)
    rw [e] at q
    norm_num at q
    refine Eq.trans ?_ q.symm
    apply lintegral_congr
    intro z
    rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),Real.norm_eq_abs,sq_abs]
  have w : (fun z => cost (x * Limit.weight J.layer z)) =
      J.layer.S.indicator (fun z => cost (x * J.layer.tag z)) := by
    ext z
    by_cases p : z ∈ J.layer.S <;> simp [Limit.weight,p]
  change (∫⁻ z, cost (x * Limit.weight J.layer z) ∂marks a) ≤ _
  rw [w,lintegral_indicator J.layer.measurable,ENNReal.rpow_two]
  refine (lintegral_mono (g:=fun z => ‖x * J.layer.tag z‖ₑ^2) (fun _ => min_le_left ..)).trans ?_
  simp only [eNorm_mul,mul_pow]
  rw [lintegral_const_mul' _ _ (by finiteness)]
  change ‖x‖ₑ^2 * ∫⁻ z, ‖J.layer.tag z‖ₑ^2 ∂J.measure ≤ _
  rw [var,mul_comm]

theorem row_scale_bound (i : Option Stable.Index) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n, Limit.ScaleBound (source i) (Limit.weight (row i n).layer)
      (orderedAlpha i) C := by
  cases i with
  | none => exact ⟨2,by norm_num,fun n => Band.white_scale_bound _ (k:=n+2) (by omega)⟩
  | some a => exact ⟨BridgeScale.C a,(BridgeScale.C_lt_top a).ne,
      fun n => Limit.truncated_scale a (k:=n+2) (by omega)⟩

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Band.white_scale_bound
#print axioms SHEUnified.L14Increment.row_scale_bound
