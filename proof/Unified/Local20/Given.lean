import Unified.Local20.Restart
import Unified.Local20.FieldMean
import Unified.Local20.JumpWindow
import Unified.Local20.RemoveCut
import Unified.Local20.RawClock

/-! Pointwise means of solutions started from positive finite measures.
Only the signed dominance step needs positivity of the two outputs. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local20
open scoped Unified.Conv
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {X Y b H J : Ω → Field} {M : ℝ≥0 → Ω → Hilbert}
    {ξ : Ω → FiniteMeasure ℝ}

theorem start_meas (hξ : Measurable[F 0] ξ) : Measurable[F 0] (start ξ) :=
  restrictHeat.continuous.measurable.comp (init_measurable.comp hξ)

theorem start_int (hξ : Measurable ξ) (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P) :
    Integrable (start ξ) P := restrictHeat.integrable_comp (init_integrable hξ hi)

variable [IsProbabilityMeasure P]

theorem field_mean (hξ : Measurable[F 0] ξ) (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (hx : FiniteWeighted P 2 X) (p : Tail.Pred F (readField X))
    (hu : Mild P (start ξ) M X) (hj : Integrable (M 1) P)
    (hc : P[start ξ + M 1 | F 0] =ᵐ[P] start ξ) :
    ∀ᵐ z ∂rectangle, P[fun ω => X ω z | F 0] =ᵐ[P] fun ω => initialField ξ ω z := by
  have hm := hξ.mono (F.le 0) le_rfl
  refine field_conditional hx p (initial_field_finite hm hi) (initial_field_meas hm)
    (fun z => ?_) (start_int hm hi) (ae_of_all _ fun ω => init_weighted (ξ ω))
    hj hu hc (start_meas hξ)
  let : MeasurableSpace Ω := F 0
  exact (initial_field_meas hξ).comp (measurable_id.prodMk measurable_const)

theorem positive_sections (p : Tail.Pred F (readField X)) (h : Positive P X) :
    ∀ᵐ z ∂rectangle, ∀ᵐ ω ∂P, 0 ≤ X ω z := by
  have hh : ∀ᵐ z ∂rectangle, ∀ᵐ ω ∂P, 0 ≤ readField X z.1.toNNReal ω z.2 := by
    refine (Measure.ae_ae_comm (p := fun ω (z : ℝ × ℝ) => 0 ≤ readField X z.1.toNNReal ω z.2)
      (measurableSet_le measurable_const p.meas)).mp ?_
    filter_upwards [h] with ω hw
    filter_upwards [ae_restrict_of_ae hw,rectangle_ae] with z hz ht
    simpa only [readField,Real.coe_toNNReal _ ht.1.1,Prod.mk.eta] using hz
  filter_upwards [hh,rectangle_ae] with z hz ht
  simpa only [readField,Real.coe_toNNReal _ ht.1.1,Prod.mk.eta] using hz

theorem signed_domination (p : Tail.Pred F (readField X)) (q : Tail.Pred F (readField Y))
    (hx : FiniteWeighted P 2 X) (hy : FiniteWeighted P 2 Y)
    (hp : Positive P X) (hq : Positive P Y)
    (hX : ∀ᵐ z ∂rectangle, P[fun ω => X ω z | F 0] =ᵐ[P] fun ω => H ω z)
    (hY : ∀ᵐ z ∂rectangle, P[fun ω => Y ω z | F 0] =ᵐ[P] fun ω => J ω z) :
    ∀ᵐ z ∂rectangle, ∀ᵐ ω ∂P, P[fun w => |(X-Y) w z| | F 0] ω ≤ (H+J) ω z := by
  filter_upwards [positive_sections p hp,positive_sections q hq,hX,hY,
    (rect_pred_integrable hx p).prod_left_ae,(rect_pred_integrable hy q).prod_left_ae]
    with z h1 h2 h3 h4 hi hj
  let x := fun ω => X ω z
  let y := fun ω => Y ω z
  have hix : Integrable x P := hi
  have hiy : Integrable y P := hj
  have he : (fun w => |(X-Y) w z|) ≤ᵐ[P] (x + y) := by
    filter_upwards [h1,h2] with ω hw hw'
    change |X ω z - Y ω z| ≤ X ω z + Y ω z
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  filter_upwards [condExp_mono (m := F 0) (hix.sub hiy).abs (hix.add hiy) he,
    condExp_add hix hiy (F 0),h3,h4] with ω hv ha hb hc
  exact hv.trans_eq (ha.trans (congrArg₂ (· + ·) hb hc))

variable {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ Hilbert}
    [F.IsComplete P] [F.IsRightContinuous]

theorem jump_field_mean {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    (hξ : Measurable[F 0] ξ) (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    {B : ℝ} (hB : 0 ≤ B) (hb : Coefficient P B b) (pb : Tail.Pred F (readField b))
    (hx : FiniteWeighted P 2 X) (p : Tail.Pred F (readField X))
    (hu : Mild P (start ξ) M X) (j : Tail.Jump e D (driver (linearInput b X)) 0 1 univ M) :
    ∀ᵐ z ∂rectangle, P[fun ω => X ω z | F 0] =ᵐ[P] fun ω => initialField ξ ω z := by
  have pc := linear_pred pb p
  have hc := linear_clock_mean a.property.1 a.property.2.le hB hb hx
  have hj := (jump_center j (driver_pred pc) MeasurableSet.univ hc (G := univ) MeasurableSet.univ).1
  exact field_mean hξ hi hx p hu hj (jump_conditional_mean hB hb hx pc j
    (start_meas hξ) (start_int (hξ.mono (F.le 0) le_rfl) hi))

theorem walsh_field_mean {W : WhiteNoise P F}
    (hξ : Measurable[F 0] ξ) (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (hb : Coefficient P (threshold 2 (Tail.gaussConst 1)) b) (pb : Tail.Pred F (readField b))
    (hx : FiniteWeighted P 2 X) (p : Tail.Pred F (readField X))
    (hu : Mild P (start ξ) M X)
    (j : Tail.Walsh W e (driver_pred (linear_pred pb p))
      (linear_clock_finite (by norm_num) le_rfl (threshold_pos _ _).le hb hx) M) :
    ∀ᵐ z ∂rectangle, P[fun ω => X ω z | F 0] =ᵐ[P] fun ω => initialField ξ ω z := by
  have hm : ∀ᵐ ω ∂P, Measurable (linearInput b X ω) := by
    filter_upwards [hb.meas,hx.meas] with ω h k using h.mul k
  have hj := (linear_half (by norm_num) le_rfl hb hx (walsh_moment j hm)
    ((j.1 1).mono (F.le _) le_rfl)).1
  exact field_mean hξ hi hx p hu hj (walsh_conditional_mean hb hx (linear_pred pb p) j
    (start_meas hξ) (start_int (hξ.mono (F.le 0) le_rfl) hi))

end Unified.Local20

#check Unified.Local20.signed_domination
#print axioms Unified.Local20.field_mean
#print axioms Unified.Local20.positive_sections
#print axioms Unified.Local20.signed_domination
#print axioms Unified.Local20.jump_field_mean
#print axioms Unified.Local20.walsh_field_mean
