import Unified.DotTakeover.G04Laplace.G04TerminalTailClockR5
import Actual.DeltaMoment
open MeasureTheory Set Filter SheTheorem Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional SHEClosed.Weighted
open scoped NNReal ENNReal Topology RealInnerProductSpace
set_option maxHeartbeats 1000000
noncomputable section
namespace SHEClosed.Actual
open Unified.Stable

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {α : Stable.Index} {D : Stable.MarkedPRM α P F} {γ : ℝ} {r T : ℝ≥0}

/-- The actual profile minus the heat evolution of X_r is exactly the
tail of the same stable compensated integral, with its actual noise law. -/
theorem stable_terminal_tail_l1 (h : Stable.LocalWeakSolution D γ μ X u)
    (hrT : r < T) (x : ℝ)
    (hf : (∫⁻ ω, Tail.clock α.val r T (probe u γ T x T) ω ∂P) ≠ ∞) :
    (∫⁻ ω, ‖(profile X (bot_le.trans_lt hrT) x ω:ℝ)-back X T x r ω‖ₑ ∂P) ≤
      ENNReal.ofReal (Tail.stableConst (finiteConstant α).toReal α.val 1) * (∫⁻ ω, Tail.clock α.val r T (probe u γ T x T) ω ∂P)^(1/α.val:ℝ) := by
  have ht : 0 < T := bot_le.trans_lt hrT
  have ha0 := zero_lt_one.trans α.property.1
  obtain ⟨I,j,hi⟩ := stable_trace h ht x
  have hp : Tail.Pred F (probe u γ T x T) :=
    Gaussian.predictable_integrand h.paths.predictable γ (terminal_meas T x)
  have ha := (ae_lt_top (hp.clock α.val r T) hf).mono fun _ hw => hw.ne
  obtain ⟨ι,hι,⟨b⟩⟩ := Tail.basis_exists ℝ
  let := hι.to_subtype
  obtain ⟨M,k⟩ := Tail.jump_exists b D hp MeasurableSet.univ ha
  have hs := k.scalarize hp MeasurableSet.univ ha 1
  have heq : markedSlice (fun ω s y => inner ℝ (1:ℝ) (probe u γ T x T s ω y)) r T univ =
      (futureSet r univ).indicator (timeMarkField γ u (terminal T x)) := by
    funext p
    by_cases h₁ : r < p.2.1
    · by_cases h₂ : p.2.1 ≤ T
      · have h₀ : 0 < p.2.1 := bot_le.trans_lt h₁
        simp [markedSlice,futureSet,timeMarkField,terminal,probe,Gaussian.integrand,onTime,h₁,h₂,h₀]
      · simp [markedSlice,futureSet,timeMarkField,terminal,probe,Gaussian.integrand,onTime,h₁,h₂]
    · simp [markedSlice,futureSet,h₁]
  rw [heq] at hs
  have he : ∀ᵐ ω ∂P, ‖(profile X ht x ω:ℝ)-back X T x r ω‖ₑ ≤ Tail.maximum r T M ω := by
    filter_upwards [j.profile_ae ht,j.heat r hrT,(hi.after r).unique hs,k.zero] with ω h₁ h₂ h₃ h₄
    rw [h₁,h₂,endpoint,add_sub_add_left_eq_sub]
    have hh := h₃ T
    simp only [min_eq_left hrT.le,Real.inner_apply,one_mul] at hh
    rw [hh]
    refine le_iSup₂_of_le (T:ℝ) ⟨by exact_mod_cast hrT.le,le_rfl⟩ ?_
    simp [h₄ r le_rfl]
  have hb := k.moment hp MeasurableSet.univ (G:=univ) MeasurableSet.univ
    (q:=1) le_rfl α.property.1
  simp only [Measure.restrict_univ,ENNReal.rpow_one] at hb
  refine ((lintegral_mono_ae he).trans hb).trans ?_
  exact mul_le_mul_of_nonneg_left (prob_power (by positivity : 0 < 1/α.val)
    ((div_le_one ha0).mpr α.property.1.le) (hp.clock α.val r T)) bot_le

end SHEClosed.Actual
#print axioms SHEClosed.Actual.stable_terminal_tail_l1
