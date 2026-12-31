import ClockPower

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

open Unified.Stable
variable [F.IsComplete P] [F.IsRightContinuous] {α : Stable.Index} {N : MarkedPRM α P F}
    {I : Finset ℤ} {M : Model I} {x : Ω → State I} {s t T : ℝ≥0}
    {X Y : Ω → Unified.Theory11.Path I} {r : Ω → ℝ≥0} {K : ℝ} {S : Strip} {k : ℕ}

open Unified.Theory13.DC30 (LocalExp RatePast)
variable {a : State I} {w : I → ℝ} {p : Unified.Theory11.Path I} {v : ℝ}

theorem charge_term (M : Model I) (α : Stable.Index)
    (hw : ∀ i, 0 ≤ w i) (x : State I) (i : I) :
    ENNReal.ofReal M.l * ‖meshWeight M w i * ((M.e i * M.b (x i)) / M.l)‖ₑ ^ α.val =
      ENNReal.ofReal (M.l * (w i * (M.e i * M.b (x i))) ^ α.val) := by
  have ee : meshWeight M w i * ((M.e i * M.b (x i)) / M.l) =
      w i * (M.e i * M.b (x i)) := by
    unfold meshWeight
    field_simp [M.hl.ne']
  have hn := jump_argument_nn M hw x i
  rw [ee, ← ofReal_norm,Real.norm_of_nonneg hn,ENNReal.ofReal_mul M.hl.le,
    ENNReal.ofReal_rpow_of_nonneg hn (zero_lt_one.trans α.property.1).le]

/-- A single clock-null set removes all left limits. This is an identity
of integrands before integration over any chosen interval. -/
theorem charge_ae (M : Model I) (α : Stable.Index)
    (hw : ∀ i, 0 ≤ w i) (hp : IsCadlag p) :
    (fun s => ∑ i, ENNReal.ofReal M.l *
      ‖meshWeight M w i * (amp M i p s / M.l)‖ₑ ^ α.val) =ᵐ[Unified.Theory11.clock]
      (fun s => ENNReal.ofReal (jumpPower M α w (p s))) := by
  filter_upwards [clock_pre hp] with s hs
  unfold jumpPower
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    mul_nonneg M.hl.le (Real.rpow_nonneg (jump_argument_nn M hw (p s) i) _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Unified.Theory11.amp,hs]
  exact charge_term M α hw (p s) i

theorem charge_finite (M : Model I) (α : Stable.Index)
    (hw : ∀ i, 0 ≤ w i) (hp : IsCadlag p) (t : ℝ≥0) :
    (∫⁻ s in Ioc (0:ℝ≥0) t, ∑ i, ENNReal.ofReal M.l *
      ‖meshWeight M w i * (amp M i p s / M.l)‖ₑ ^ α.val ∂Unified.Theory11.clock) < ∞ := by
  have hi := cadlag_clock_int (jumpPower_cont M α w) hp t
  have hf := hi.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_norm] at hf
  rw [lintegral_congr_ae (ae_restrict_of_ae (charge_ae M α hw hp))]
  simp only [Real.norm_of_nonneg (jumpPower_nn M α hw _)] at hf
  exact hf

omit m in
theorem charge_integral (M : Model I) (α : Stable.Index)
    (hw : ∀ i, 0 ≤ w i) {ω : Ω} (hp : IsCadlag (X ω)) (t : ℝ≥0) :
    cellCharge α M X (meshWeight M w) ω t =
      ∫ s in Ioc 0 t, jumpPower M α w (X ω s) ∂Unified.Theory11.clock := by
  have hi := cadlag_clock_int (jumpPower_cont M α w) hp t
  unfold cellCharge
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun s => jumpPower_nn M α hw (X ω s)) hi.1]
  exact congrArg ENNReal.toReal
    (lintegral_congr_ae (ae_restrict_of_ae (charge_ae M α hw hp)))

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.charge_term
#print axioms Unified.Theory12.DC30.charge_term
#check Unified.Theory12.DC30.charge_ae
#print axioms Unified.Theory12.DC30.charge_ae
#check Unified.Theory12.DC30.charge_finite
#print axioms Unified.Theory12.DC30.charge_finite
#check Unified.Theory12.DC30.charge_integral
#print axioms Unified.Theory12.DC30.charge_integral
