import Unified.Local20.JumpLimit
import Unified.Local20.ConditionalMean

/-! Conditional means of the original Hilbert-valued compensated integral. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local20
open Unified.Stable
open scoped Unified.Conv
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ Hilbert}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {M : ℝ≥0 → Ω → Hilbert}
    {b V : Ω → Field} {S : Ω → Hilbert}

theorem jump_center {H : ℝ≥0 → Ω → ℝ → Hilbert} {r T : ℝ≥0} {B : Set Point}
    (j : Tail.Jump e D H r T B M) (h : Tail.Pred F H) (hB : MeasurableSet B)
    (hc : (∫⁻ ω, Tail.clock a.val r T H ω ^ (1/a.val) ∂P) < ∞)
    {G : Set Ω} (hG : MeasurableSet[F 0] G) :
    Integrable (M T) P ∧ (∫ ω in G, M T ω ∂P) = 0 := by
  have hp := zero_lt_one.trans a.property.1
  have hm : Integrable (M T) P := by
    refine ⟨((j.1 T).mono (F.le T) le_rfl).aestronglyMeasurable, ?_⟩
    have hi := j.moment h hB (show MeasurableSet[F r] (univ : Set Ω) from MeasurableSet.univ)
      (q := 1) le_rfl a.property.1
    simp only [Measure.restrict_univ, ENNReal.rpow_one] at hi
    refine lt_of_le_of_lt (lintegral_mono_ae ?_)
      (hi.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc))
    filter_upwards [Tail.maximum_eq j.zero T] with ω hw
    rw [hw]
    exact le_iSup₂_of_le T le_rfl le_rfl
  refine ⟨hm, e.repr.injective ?_⟩
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
    ← integral_inner hm.integrableOn,inner_zero_right]
  refine (compensated_center (H := fun ω s y => Tail.component e H i s ω y)
    (Tail.component_pred e h i) (j.2.2 i) ?_ hG).2
  refine (lintegral_mono fun ω => ?_).trans_lt hc
  rw [amplitudeClock_eq]
  exact ENNReal.rpow_le_rpow (Tail.clock_mono hp.le (Tail.component_le e i) r T ω) (by positivity)

theorem jump_conditional_mean {B : ℝ} (hB : 0 ≤ B) (hb : Coefficient P B b)
    (hv : FiniteWeighted P 2 V) (p : Tail.Pred F (readField (linearInput b V)))
    (j : Tail.Jump e D (driver (linearInput b V)) 0 1 univ M)
    (hs : Measurable[F 0] S) (hi : Integrable S P) :
    P[S + M 1 | F 0] =ᵐ[P] S := by
  have hc := linear_clock_mean a.property.1 a.property.2.le hB hb hv
  have hu {G : Set Ω} (hG : MeasurableSet[F 0] G) :=
    jump_center j (driver_pred p) MeasurableSet.univ hc hG
  have hm := (hu (G := univ) MeasurableSet.univ).1
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le 0) (hi.add hm)
    (fun _ _ _ => hi.integrableOn) ?_ hs.stronglyMeasurable.aestronglyMeasurable).symm
  intro G hG _
  simp only [Pi.add_apply]
  rw [integral_add hi.integrableOn hm.integrableOn,(hu hG).2,add_zero]

theorem jump_heat_mean {ξ : Ω → FiniteMeasure ℝ}
    (hξ : Measurable[F 0] ξ) (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    {B : ℝ} (hB : 0 ≤ B) (hb : Coefficient P B b) (hv : FiniteWeighted P 2 V)
    (p : Tail.Pred F (readField (linearInput b V)))
    (j : Tail.Jump e D (driver (linearInput b V)) 0 1 univ M) :
    let X := fun ω => restrictHeat (Conv.init 1 (ξ ω))
    ∀ᵐ ω ∂P, P[X + M 1 | F 0] ω =ᵐ[slab]
      fun q => weight q * HeatStart.evolve (ξ ω) q.1 q.2 := by
  intro X
  have hs : Measurable[F 0] X := restrictHeat.continuous.measurable.comp
    (init_measurable.comp hξ)
  have hX : Integrable X P := restrictHeat.integrable_comp
    (init_integrable (hξ.mono (F.le 0) le_rfl) hi)
  filter_upwards [jump_conditional_mean hB hb hv p j hs hX] with ω hw
  rw [hw]
  exact init_weighted (ξ ω)

end Unified.Local20

#check Unified.Local20.jump_heat_mean
#print axioms Unified.Local20.jump_center
#print axioms Unified.Local20.jump_conditional_mean
#print axioms Unified.Local20.jump_heat_mean
