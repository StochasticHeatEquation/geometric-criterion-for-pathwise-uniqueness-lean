import Unified.Local16.Optional
import Unified.Local16.Before
import Unified.Local16.Projection

/-! A nonnegative likelihood may vanish under P. We restrict the optional
test to the predictable region where the left likelihood is positive.
Under Q this removes no point. Under P the missing left weight is zero. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
  Unified.Tail Unified.Local16.Bias
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Test

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] (D : MarkedPRM a P F) (w : Test a F)
  {Z : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {b : Ω × Point → ℝ}

theorem weighted (ω : Ω) (N : Measure Point) (T : ℝ≥0) (f : Point → ℝ≥0∞) :
    (∫⁻ p in w.chosen ω ∩ before T, f p ∂N) =
      ∫⁻ p in before T, f p * ENNReal.ofReal (w.k (ω,p)) ∂N := by
  rw [← Measure.restrict_restrict (w.chosen_meas ω),← lintegral_indicator (w.chosen_meas ω)]
  refine lintegral_congr fun p => ?_
  rcases w.binary (ω,p) with h|h <;> simp [chosen,h]

theorem optional_field [F.IsComplete P] (hm : Martingale Z F P)
    (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω))
    (hi : (∫⁻ ω, peak (size Z) T ω ∂P) < ∞) :
    (∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (w.k (ω,p)) ∂D.N ω ∂law P Z T) =
      ∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (Z p.1 ω) *
        ENNReal.ofReal (w.k (ω,p)) ∂D.N ω ∂P := by
  refine Eq.trans ?_ ((w.optional D hm hn hc hi).trans ?_)
  · refine lintegral_congr fun ω => ?_
    simpa using (w.weighted ω (D.N ω) T (fun _ => 1)).symm
  · exact lintegral_congr fun ω => w.weighted ω _ T (fun p => ENNReal.ofReal (Z p.1 ω))

theorem optional_factor [F.IsComplete P] (hm : Martingale Z F P)
    (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω))
    (hi : (∫⁻ ω, peak (size Z) T ω ∂P) < ∞)
    (hpos : ∀ᵐ ω ∂law P Z T, ∀ᵐ p ∂(D.N ω).restrict (before T), 0 < leftWeight Z (ω,p))
    (hj : ∀ᵐ ω ∂P, ∀ᵐ p ∂D.N ω, 0 < leftWeight Z (ω,p) →
      Z p.1 ω = leftWeight Z (ω,p) * b (ω,p))
    (hb : MarkedPredictable F b) :
    (∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (w.k (ω,p)) ∂D.N ω ∂law P Z T) =
      ∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (leftWeight Z (ω,p)) *
        ENNReal.ofReal (b (ω,p) * w.k (ω,p)) ∂intensity a ∂P := by
  have hl := leftWeight_pred (Z := Z) (F := F) (fun t => (hm.1 t).measurable)
  have hk : MarkedPredictable F (fun z => b z * w.k z) := Measurable.mul hb w.pred
  rw [← campbell_before D hl hk T]
  refine Eq.trans ?_ (((w.guard hl).optional_field D hm hn hc hi).trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [hpos] with ω hw
    apply lintegral_congr_ae
    filter_upwards [hw] with p hp
    simp only [guard,ite_eq_left hp]
  · apply lintegral_congr_ae
    filter_upwards [hj] with ω hw
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hw] with p hp
    by_cases h : 0 < leftWeight Z (ω,p)
    · rw [hp h,ENNReal.ofReal_mul h.le,mul_assoc]
      rcases w.binary (ω,p) with he|he <;> simp [guard,h,he]
    · simp [guard,h,ENNReal.ofReal_eq_zero.mpr (not_lt.mp h)]

end Unified.Local16.Test
