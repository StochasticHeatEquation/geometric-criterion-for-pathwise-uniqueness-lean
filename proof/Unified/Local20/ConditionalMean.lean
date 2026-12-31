import Unified.Local20.LinearMean
import Unified.Local20.Operator
import Unified.Local20.InitialHeat

/-! The Walsh solution has conditional Hilbert mean equal to the weighted
heat evolution of the random start. This does not identify pointwise
conditional expectations of arbitrary representatives. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local20
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {b V : Ω → Field} {S : Ω → Hilbert} {M : ℝ≥0 → Ω → Hilbert}
    {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ Hilbert}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F}

theorem walsh_conditional_mean
    (hb : Coefficient P (threshold 2 (Tail.gaussConst 1)) b) (hv : FiniteWeighted P 2 V)
    (p : Tail.Pred F (readField (linearInput b V)))
    (j : Tail.Walsh W e (driver_pred p)
      (linear_clock_finite (by norm_num) le_rfl (threshold_pos _ _).le hb hv) M)
    (hs : Measurable[F 0] S) (hi : Integrable S P) :
    P[S + M 1 | F 0] =ᵐ[P] S := by
  have hmeas : ∀ᵐ ω ∂P, Measurable (linearInput b V ω) := by
    filter_upwards [hb.meas,hv.meas] with ω hw hw' using hw.mul hw'
  have hm := (linear_half (by norm_num) le_rfl hb hv (walsh_moment j hmeas)
    ((j.1 1).mono (F.le _) le_rfl)).1
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le 0) (hi.add hm)
    (fun _ _ _ => hi.integrableOn) ?_ hs.stronglyMeasurable.aestronglyMeasurable).symm
  intro G hG _
  have hz : (∫ ω in G, M 1 ω ∂P) = 0 := by
    let x := ∫ ω in G, M 1 ω ∂P
    have hh := walsh_linear_center (threshold_pos _ _).le hb hv (p := p) j hG x
    rw [integral_inner hm.integrableOn] at hh
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp (show ⟪x,x⟫_ℝ = 0 from hh)
  simp only [Pi.add_apply]
  rw [integral_add hi.integrableOn hm.integrableOn,hz,add_zero]

theorem walsh_heat_mean {ξ : Ω → FiniteMeasure ℝ}
    (hξ : Measurable[F 0] ξ) (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (hb : Coefficient P (threshold 2 (Tail.gaussConst 1)) b) (hv : FiniteWeighted P 2 V)
    (p : Tail.Pred F (readField (linearInput b V)))
    (j : Tail.Walsh W e (driver_pred p)
      (linear_clock_finite (by norm_num) le_rfl (threshold_pos _ _).le hb hv) M) :
    let S := fun ω => restrictHeat (Conv.init 1 (ξ ω))
    ∀ᵐ ω ∂P, P[S + M 1 | F 0] ω =ᵐ[slab]
      fun q => weight q * HeatStart.evolve (ξ ω) q.1 q.2 := by
  intro S
  have hs : Measurable[F 0] S := restrictHeat.continuous.measurable.comp
    (init_measurable.comp hξ)
  have hS : Integrable S P := restrictHeat.integrable_comp
    (init_integrable (hξ.mono (F.le 0) le_rfl) hi)
  filter_upwards [walsh_conditional_mean hb hv p j hs hS] with ω hw
  rw [hw]
  exact init_weighted (ξ ω)

end Unified.Local20

#check Unified.Local20.walsh_heat_mean
#print axioms Unified.Local20.walsh_conditional_mean
#print axioms Unified.Local20.walsh_heat_mean
