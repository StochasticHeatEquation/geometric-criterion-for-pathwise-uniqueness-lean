import Unified.Local20.Given
import Unified.Local20.JumpFixed

/-! All clauses of linearWitness (24c8b2aa) on the restarted unit slab.
G is the earlier conditioning algebra. The two positive initial measures
must be the Jordan parts for the sum of their heat terms to represent
the heat evolution of total variation. No Jordan identity is assumed here. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local20

def witness {Ω : Type*} (G T : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω)
    (U H : Ω → Field) (R : Ω → ℝ) (a A : ℝ) : Prop :=
  Integrable (Function.uncurry U) (P.prod rectangle) ∧
  Integrable (Function.uncurry H) (P.prod rectangle) ∧
  ∃ V : Ω → Field, Integrable (Function.uncurry V) (P.prod rectangle) ∧
    (∀ᵐ ω ∂P, Measurable (fun z => weight z * |U ω z - V ω z|) ∧
      Integrable (fun z => (weight z * |U ω z - V ω z|)^2) slab) ∧
    Integrable (weightedNorm U V) P ∧
    (∀ᵐ z ∂rectangle, ∀ᵐ ω ∂P, P[fun w => |V w z| | T] ω ≤ H ω z) ∧
    (∀ᵐ ω ∂P, P[weightedNorm U V | G] ω ≤ A * P[fun w => R w ^ (1/a) | G] ω)

variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {X Y U V H R b : Ω → Field} {S : Ω → Hilbert} {M N L : ℝ≥0 → Ω → Hilbert}
    {ξ η : Ω → FiniteMeasure ℝ}

omit [IsProbabilityMeasure P] in
theorem witness_of_comparison {a A : ℝ} (ha : 0 < a)
    (pu : Tail.Pred F (readField U)) (pv : Tail.Pred F (readField V))
    (iu : FiniteWeighted P 2 U) (iv : FiniteWeighted P 2 V)
    (hr : FiniteWeighted P a R) (hh : Integrable (Function.uncurry H) (P.prod rectangle))
    (hd : ∀ᵐ z ∂rectangle, ∀ᵐ ω ∂P, P[fun w => |V w z| | F 0] ω ≤ H ω z)
    (hc : ∀ᵐ ω ∂P, P[normAt 2 (U-V) | G] ω ≤ A * P[normAt a R | G] ω) :
    witness G (F 0) P U H (residualClock a R) a A := by
  have hx := finite_sub_pred pu pv iu iv
  obtain ⟨hi,he⟩ := conditional_clock ha hx hr hc
  refine ⟨rect_pred_integrable iu pu,hh,V,rect_pred_integrable iv pv,?_,hi,hd,he⟩
  filter_upwards [hx.meas,hx.finite] with ω hm hf
  refine ⟨measurable_weight.mul (continuous_abs.measurable.comp hm), ?_⟩
  have hh' := (wNorm_clock (by norm_num : (0:ℝ) < 2) hm hf).1
  unfold density at hh'
  simpa only [Real.rpow_two, mul_pow,Pi.sub_apply] using hh'

omit [IsProbabilityMeasure P] in
theorem initial_field_int (hξ : Measurable ξ) (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P) :
    Integrable (Function.uncurry (initialField ξ)) (P.prod rectangle) :=
  (rect_integrable (initial_field_finite hξ hi) (initial_field_meas hξ).aestronglyMeasurable).2

variable {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ Hilbert}
    [F.IsComplete P] [F.IsRightContinuous]

theorem jump_witness {a : Stable.Index} {D : Stable.MarkedPRM a P F} (hG : G ≤ F 0)
    (hξ : Measurable[F 0] ξ) (iξ : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (hη : Measurable[F 0] η) (iη : Integrable (fun ω => ((η ω).mass : ℝ)) P)
    (hb : Coefficient P (threshold a.val (stableCost a)) b) (pb : Tail.Pred F (readField b))
    (pu : Tail.Pred F (readField U)) (px : Tail.Pred F (readField X)) (py : Tail.Pred F (readField Y))
    (iu : FiniteWeighted P 2 U) (ix : FiniteWeighted P 2 X) (iy : FiniteWeighted P 2 Y)
    (ir : FiniteWeighted P a.val R) (pr : Tail.Pred F (readField (forcing b U R)))
    (hu : Mild P (start ξ - start η) M U) (hx : Mild P (start ξ) N X) (hy : Mild P (start η) L Y)
    (j : Tail.Jump e D (driver (forcing b U R)) 0 1 univ M)
    (k : Tail.Jump e D (driver (linearInput b X)) 0 1 univ N)
    (l : Tail.Jump e D (driver (linearInput b Y)) 0 1 univ L)
    (hX : Positive P X) (hY : Positive P Y) :
    witness G (F 0) P U (initialField ξ + initialField η)
      (residualClock a.val R) a.val (errorCost (stableCost a)) := by
  have hB := (threshold_pos a.val (stableCost a)).le
  have h1 := jump_field_mean hξ iξ hB hb pb ix px hx k
  have h2 := jump_field_mean hη iη hB hb pb iy py hy l
  have hd := signed_domination px py ix iy hX hY h1 h2
  have iv := finite_sub_pred px py ix iy
  have pv := pred_sub px py
  have q := linear_pred pb pv
  have hf := linear_clock_finite a.property.1 a.property.2.le hB hb iv
  obtain ⟨Z,hZ⟩ := Tail.jump_exists e D (driver_pred q) MeasurableSet.univ hf
  have hv : Mild P (start ξ - start η) Z (X-Y) := by
    refine difference_mild hx hy (terminal_sub e fun i => ?_)
    refine Couple.jump_before (t := 1) (never F) (driver_pred (linear_pred pb px))
      (driver_pred (linear_pred pb py)) (driver_pred q)
      (linear_clock_finite a.property.1 a.property.2.le hB hb ix)
      (linear_clock_finite a.property.1 a.property.2.le hB hb iy) hf k l hZ (e i) ?_ ?_
    · rw [input_sub]
      exact driver_sub _ _ _
    · intro s ω z hs
      simp [driver_late _ ω z hs]
  exact witness_of_comparison (zero_lt_one.trans a.property.1) pu pv iu iv ir
    ((initial_field_int (hξ.mono (F.le 0) le_rfl) iξ).add
      (initial_field_int (hη.mono (F.le 0) le_rfl) iη)) hd
    (jump_comparison hG hb hu hv iu iv ir pr q j hZ)

end Unified.Local20

#check Unified.Local20.jump_witness
#print axioms Unified.Local20.witness_of_comparison
#print axioms Unified.Local20.initial_field_int
#print axioms Unified.Local20.jump_witness
