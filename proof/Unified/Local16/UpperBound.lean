import Unified.Local16.TrueMass

/-! Only the larger deterministic start needs an expected root-clock
estimate when the two solutions are ordered. -/
open MeasureTheory Set Filter Topology Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ : ℝ}

theorem lower_root (hξ : 0 < ξ) (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hu : RootBound a P A ξ γ u) : RootBound a P A ξ γ v := by
  have ha := zero_lt_one.trans a.property.1
  have hγ0 := (one_div_pos.mpr ha).le.trans hγ.1
  intro T
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (hu T)
  filter_upwards [current_order hx.paths hy.paths ho] with ω hw
  apply ENNReal.rpow_le_rpow _ (one_div_pos.mpr ha).le
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (nnreal_time
    (R := fun s => ∀ᵐ y ∂volume, v s ω y ≤ u s ω y) hw)] with s hs
  apply lintegral_mono_ae
  filter_upwards [hs] with y hy
  have hv := (shifted_increment A y hξ hγ0 hγ.2.le (NNReal.coe_nonneg (v s ω y))).1
  rw [show shifted A ξ γ y 0 = 0 by simp [shifted],sub_zero] at hv
  have he := sub_nonneg.mp (shifted_increment A y hξ hγ0 hγ.2.le (NNReal.coe_le_coe.mpr hy)).1
  apply ENNReal.rpow_le_rpow _ ha.le
  rw [Real.eNorm_eq_ofReal_abs,Real.eNorm_eq_ofReal_abs,abs_of_nonneg hv,
    abs_of_nonneg (hv.trans he)]
  exact ENNReal.ofReal_le_ofReal he

end Unified.Local16
