import Actual.WhiteRamp
import Actual.JumpRamp
import SHEClosed.Conditional.MarkedClock

open MeasureTheory Set SheTheorem Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional SHEClosed.Weighted Filter
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {a γ : ℝ}

open Classical in
def amplitude (b : Scheme a) (γ : ℝ) (v : Paths.Field Ω) : Paths.Field Ω :=
  fun t ω y => match b with
    | .power => ((v t ω y : ℝ)^γ).toNNReal
    | .regularized ξ _ A _ _ _ =>
      if y ∈ A then (((v t ω y : ℝ)+ξ)^γ - ξ^γ).toNNReal else 0

theorem amplitude_pred (b : Scheme a) (γ : ℝ) (hv : Paths.PredictableField F.predictable v) :
    Paths.PredictableField F.predictable (amplitude b γ v) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => v z.1.1 z.1.2 z.2) := hv
  have hu := NNReal.continuous_coe.measurable.comp hm
  cases b with
  | power => exact measurable_real_toNNReal.comp (hu.pow_const γ)
  | regularized ξ _ A hA _ _ =>
    exact Measurable.ite (measurable_snd hA.measurableSet)
      (measurable_real_toNNReal.comp (((hu.add_const ξ).pow_const γ).sub_const (ξ^γ))) measurable_const

omit m in
theorem amplitude_le (b : Scheme a) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (t : ℝ≥0) (ω : Ω) (y : ℝ) : (amplitude b γ v t ω y : ℝ) ≤ (v t ω y : ℝ)^γ := by
  have hr := Real.rpow_nonneg (v t ω y).val_nonneg γ
  cases b with
  | power => exact (Real.coe_toNNReal _ hr).le
  | regularized ξ hξ A _ _ _ =>
    by_cases hy : y ∈ A
    · simp only [amplitude,hy,ite_true,Real.coe_toNNReal',sup_le_iff]
      exact ⟨sub_le_iff_le_add.mpr (Real.rpow_add_le_add_rpow (v t ω y).val_nonneg hξ.le hg hg'),hr⟩
    · simpa [amplitude,hy] using hr

/-- Local L¹ and L² constraints on the predictable representative. -/
def LocalField (P : Measure Ω) (v : Paths.Field Ω) :=
  ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ z, (field v ω z : ℝ≥0∞) ∂Clock.spaceTime T) < ∞ ∧
    (∫⁻ z, (field v ω z : ℝ≥0∞)^(2:ℕ) ∂Clock.spaceTime T) < ∞

theorem limit_inputs (b : Scheme a) (ha : 1 < a) (ha' : a ≤ 2) (hg : 1/a ≤ γ) (hg' : γ < 1)
    (hv : Paths.PredictableField F.predictable v) (hl : LocalField P v) :
    Inputs P F a 1 (amplitude b γ v) := by
  have ha0 := zero_lt_one.trans ha
  have hg0 := (div_nonneg zero_le_one ha0.le).trans hg
  have hj := (div_le_iff₀' ha0).mp hg
  have hj' : a*γ ≤ 2 := by nlinarith
  apply inputs_coefficient (γ:=γ) (v:=amplitude b γ v) (u:=v) _ ha0
    (amplitude_pred b γ hv) (amplitude_le b hg0 hg'.le)
  refine ⟨hg0,hv,?_⟩
  filter_upwards [hl] with ω hw T
  apply lt_of_le_of_lt _ (ENNReal.add_lt_top.mpr (hw T))
  have hm : Measurable (field v ω) := (field_measurable F hv).comp ((measurable_const (a:=ω)).prodMk measurable_id)
  rw [← lintegral_add_left hm.coe_nnreal_ennreal]
  apply lintegral_mono
  intro z
  change (field v ω z : ℝ≥0∞)^(a*γ) ≤ _
  rcases le_total (field v ω z : ℝ≥0∞) 1 with h|h
  · apply le_trans _ (le_add_of_nonneg_right zero_le)
    simpa using ENNReal.rpow_le_rpow_of_exponent_ge h hj
  · apply le_trans _ (le_add_of_nonneg_left zero_le)
    simpa only [ENNReal.rpow_two] using ENNReal.rpow_le_rpow_of_exponent_le h hj'

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

theorem gaussian_limit_ramps (W : WhiteNoise P F) (b : Scheme 2)
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (hv : Paths.PredictableField F.predictable v)
    (hl : LocalField P v) :
    ∃ h : Gaussian.Multiplier W 1 (amplitude b γ v), ∀ f : ℝ →ᵇ ℝ,
      TimeIBP P (fun ω t => h.noise t.toNNReal (fun z => f z.2) ω) (rampAt h.noise f) :=
  ⟨⟨limit_inputs b (by norm_num) le_rfl hg hg' hv hl⟩,white_ramps _⟩

theorem stable_limit_ramps {α : Stable.Index} (D : Stable.MarkedPRM α P F) (b : Scheme α.val)
    (hg : 1/α.val ≤ γ) (hg' : γ < 1) (hv : Paths.PredictableField F.predictable v)
    (hl : LocalField P v) :
    ∃ I : Test → ℝ≥0 → Ω → ℝ, (∀ g, Good g →
      Stable.Compensated D (Stable.timeMarkField 1 (amplitude b γ v) g) (I g) ∧ Adapted F (I g) ∧
        ∀ ω, IsCadlag (fun t => I g t ω)) ∧
      ∀ f : ℝ →ᵇ ℝ, TimeIBP P (fun ω t => I (fun z => f z.2) t.toNNReal ω)
        (rampAt (fun T g => I g T) f) :=
  jump_ramps D (limit_inputs b α.property.1 α.property.2.le hg hg' hv hl)
end SHEClosed.Actual
