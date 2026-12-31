import Unified.DotTakeover.GroupClockConditional

/- Event formulation at exactly F r, without a replacement filtration.
   The pole with exponent one is the original nonnegative amplitude. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open Unified Unified.Tail Unified.Local16.ClockRoot
open Group13.Absorbing Group13.Back
open SHEClosed.Actual (amplitude)
open SHEClosed.Conditional (Scheme)
open scoped NNReal ENNReal
noncomputable section
namespace ClockHit
variable {Ω : Type*} {a γ x : ℝ} {r : ℝ≥0} {b : Paths.Field Ω}

theorem actual_clock (ha : 0 < a) (x : ℝ) (r s : ℝ≥0) (b : Paths.Field Ω) (w : Ω) :
    clock a r s (pole 1 x 1 b) w =
      ∫⁻ v in Ioc (r:ℝ) s, ∫⁻ z, ENNReal.ofReal
        ((heatKernel (1-v) (x-z) * (b v.toNNReal w z : ℝ))^a) := by
  unfold clock
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  apply lintegral_congr
  intro z
  have h0 := (NNReal.coe_nonneg r).trans hv.1.le
  have hp := mul_nonneg (heatKernel_nonneg (1-v) (x-z)) (NNReal.coe_nonneg (b v.toNNReal w z))
  rw [pole,NNReal.coe_one,Real.coe_toNNReal _ h0,Real.rpow_one,Real.eNorm_of_nonneg hp,
    ENNReal.ofReal_rpow_of_nonneg hp ha.le]

variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {G : Set Ω} {n : ℕ}

theorem Statement.on_history (st : Statement P F X b a γ x r n) (hG : MeasurableSet[F r] G) :
    (∫⁻ w in G, amount a r (pole 1 x 1 b) n w ∂P) ≤
    ∫⁻ w in G, ENNReal.ofReal (C a γ * (start X x r w ^ (a*γ) +
      (P[stoppedReal a x r b n | F r] w)^γ)) ∂P := by
  let U := stoppedReal a x r b n
  have hp : 0 ≤ᵐ[P] U := ae_of_all _ fun _ => ENNReal.toReal_nonneg
  have hp' : 0 ≤ᵐ[P] P[U | F r] := condExp_nonneg hp
  have he (w) : amount a r (pole 1 x 1 b) n w = ENNReal.ofReal (U w) :=
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (st.finite w))).symm
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal (show IntegrableOn U G P from st.integrable.integrableOn)
    (ae_restrict_of_ae hp),← setIntegral_condExp (F.le r) st.integrable hG,
    ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn (ae_restrict_of_ae hp')]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae st.estimate] with w hw using ENNReal.ofReal_le_ofReal hw

variable [F.IsComplete P] [F.IsRightContinuous] {d : Driver P F a} {c : Scheme a}
    {μ : FiniteMeasure ℝ} {u : Paths.Field Ω}

theorem conditional_stopped_clock_event (path : Local16.SchemePath d c γ μ X u) (x : ℝ)
    (hr : r < 1) (hn : 1 ≤ n) (hG : MeasurableSet[F r] G) :
    (∫⁻ w in G, amount a r (pole 1 x 1 (amplitude c γ u)) n w ∂P) ≤
    ∫⁻ w in G, ENNReal.ofReal (C a γ * (start X x r w ^ (a*γ) +
      (P[stoppedReal a x r (amplitude c γ u) n | F r] w)^γ)) ∂P :=
  (conditional_stopped_clock path x hr n hn).on_history hG

end ClockHit
#print axioms ClockHit.actual_clock
#print axioms ClockHit.conditional_stopped_clock_event
