import Unified.TailJump

/-! Real homogeneity of the scalar compensated integral. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable

variable {α : Index} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω × Point → ℝ}

theorem LocalCost.mul (hg : LocalCost α P g) (c : ℝ) :
    LocalCost α P (fun z ↦ c * g z) := by
  let B := max (‖c‖ₑ^2) ‖c‖ₑ
  have hB : B ≠ ∞ := (max_lt (ENNReal.pow_lt_top (by simp)) (by simp)).ne
  intro T
  filter_upwards [hg T] with ω hw
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hB) hw)
  unfold spent
  rw [← lintegral_const_mul' _ _ hB]
  apply lintegral_mono
  intro p
  simp only [cost,eNorm_mul,mul_pow]
  rw [mul_min_of_nonneg _ _ zero_le]
  exact min_le_min (mul_le_mul_left (le_max_left ..) _) (mul_le_mul_left (le_max_right ..) _)

variable {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM α P F} {I : ℝ≥0 → Ω → ℝ}

theorem Compensated.mul (hi : Compensated D g I) (c : ℝ) :
    Compensated D (fun z ↦ c * g z) (fun t ω ↦ c * I t ω) := by
  have hp : MarkedPredictable F (fun z ↦ c * g z) := Measurable.mul measurable_const hi.predictable
  have hc := hi.localCost.mul c
  rcases eq_or_ne c 0 with h0|h0
  · subst c
    simpa [Pi.zero_def] using Compensated.zero D
  let u := trunc (exhaustion α) Nat.cast g
  have hu : Approx α F g u := canonical hi.predictable α
  let v := fun n z ↦ c * u n z
  have hv : Approx α F (fun z ↦ c * g z) v := by
    constructor
    · intro n
      obtain ⟨A,hA⟩ := (hu.finite n).support
      obtain ⟨B,hB⟩ := (hu.finite n).bounded
      refine ⟨Measurable.mul measurable_const (hu.finite n).pred,⟨‖c‖*B,fun z ↦ ?_⟩,
        ⟨A,fun z hz ↦ by simp [v,hA z hz]⟩⟩
      rw [show v n z = c * u n z from rfl,norm_mul]
      exact mul_le_mul_of_nonneg_left (hB z) (norm_nonneg _)
    · intro n z
      simp only [v,abs_mul]
      exact mul_le_mul_of_nonneg_left (hu.dom n z) (abs_nonneg _)
    · exact fun z ↦ (hu.lim z).const_mul c
  apply IsIntegral.compensated _ hp hc
  apply (D.approx_iff hc hp hv _).mp
  intro T ε he
  have hc' := abs_pos.mpr h0
  have ht := (D.canonical_iff g I).mpr hi.isIntegral T _ (div_pos he hc')
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ bot_le) ?_
  intro n
  apply measure_mono
  rintro ω ⟨s,hs,hx⟩
  have hd : D.value (v n) s ω = c * D.value (u n) s ω := by
    unfold MarkedPRM.value raw v
    rw [integral_const_mul,integral_const_mul,mul_sub]
  rw [hd,← mul_sub,abs_mul,mul_comm,← div_lt_iff₀ hc'] at hx
  exact ⟨s,hs,hx⟩

end Unified.Stable
#print axioms Unified.Stable.Compensated.mul
