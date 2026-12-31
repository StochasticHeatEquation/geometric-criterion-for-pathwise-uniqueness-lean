import Unified.LipLocal

/-! On the active set, the α-clock root is an Lᵅ norm. For α < 2
the finite support of the coefficient makes the L² comparison finite.
For α = 2 the support factor is exactly one, even on the whole line. -/
open MeasureTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Couple.Lip
open Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T r t : ℝ≥0} {τ : Ω → WithTop ℝ≥0}
    {u v : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {M N L : ℝ≥0 → Ω → Space}
variable {b : ℝ → ℝ → ℝ} {A : Set ℝ} {K α : ℝ} {d : ℝ≥0}

def factor (α : ℝ) (A : Set ℝ) (T : ℝ≥0) :=
  (Clock.spaceTime T (Prod.snd ⁻¹' A)) ^ (1/α - 1/2 : ℝ)

theorem factor_finite (ha : 0 < α) (ha' : α ≤ 2) (hA : α = 2 ∨ volume A ≠ ∞)
    (T : ℝ≥0) : factor α A T ≠ ∞ := by
  rcases hA with rfl|hA
  · simp [factor]
  have hp : 0 ≤ (1/α - 1/2 : ℝ) := sub_nonneg.mpr (one_div_le_one_div_of_le ha ha')
  apply (ENNReal.rpow_lt_top_of_nonneg hp _).ne
  rw [Clock.spaceTime,show (Prod.snd ⁻¹' A : Set (ℝ × ℝ)) = univ ×ˢ A by ext; simp,
    Measure.prod_prod,Measure.restrict_apply_univ,Real.volume_Ioc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA

theorem factor_mono (ha : 0 < α) (ha' : α ≤ 2) {U : ℝ≥0} (ht : T ≤ U) :
    factor α A T ≤ factor α A U := by
  apply ENNReal.rpow_le_rpow _
    (sub_nonneg.mpr (one_div_le_one_div_of_le ha ha'))
  exact Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right
    (NNReal.coe_le_coe.mpr ht)) le_rfl) le_rfl _

theorem clock_norm (ha : 0 < α) {H : ℝ≥0 → Ω → ℝ → Space}
    (hp : Tail.Pred F H) (T : ℝ≥0) (ω : Ω) :
    Tail.clock α 0 T H ω ^ (1/α) =
      eLpNorm (slice H ω) (ENNReal.ofReal α) (Clock.spaceTime T) := by
  have hm := slice_meas hp ω
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr ha).ne'
    ENNReal.ofReal_ne_top hm.aestronglyMeasurable, ENNReal.toReal_ofReal ha.le,
    Clock.spaceTime,lintegral_prod _ (hm.eNorm.pow_const _).aemeasurable]
  rfl

theorem clock_bound (ha : 0 < α) (ha' : α ≤ 2) (hb : Coefficient b A K)
    (hp : Tail.Pred F (driver b T τ u v)) (ht : T ≤ r + d) {ω : Ω}
    (hz : error τ u v r ω = 0) :
    Tail.clock α 0 T (driver b T τ u v) ω ^ (1/α) ≤
      factor α A T * (ENNReal.ofReal (K * heatNorm d) * error τ u v T ω) := by
  let Z := slice (driver b T τ u v) ω
  let B : Set (ℝ × ℝ) := Prod.snd ⁻¹' A
  let ν := Clock.spaceTime T
  have hB : MeasurableSet B := measurable_snd hb.set
  have hZ : Measurable Z := slice_meas hp ω
  have hr : eLpNorm Z (ENNReal.ofReal α) ν =
      eLpNorm Z (ENNReal.ofReal α) (ν.restrict B) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hB.nullMeasurableSet]
    exact congrArg (fun f => eLpNorm f (ENNReal.ofReal α) ν)
      (slice_supported hb T τ u v ω).symm
  have hpq : ENNReal.ofReal α ≤ 2 := by
    simpa using ENNReal.ofReal_le_ofReal ha'
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
    (μ := ν.restrict B) (f := Z) hpq (ENNReal.ofReal_pos.mpr ha)
  rw [Measure.restrict_apply_univ,ENNReal.toReal_ofReal ha.le,ENNReal.toReal_ofNat,
    mul_comm] at hle
  rw [clock_norm ha hp]
  refine hr.le.trans (hle.trans (mul_le_mul_right ?_ _))
  refine (eLpNorm_mono_measure Z Measure.restrict_le_self).trans ?_
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hZ.aestronglyMeasurable (short_norm hb ht hz) 2

end Unified.Couple.Lip
