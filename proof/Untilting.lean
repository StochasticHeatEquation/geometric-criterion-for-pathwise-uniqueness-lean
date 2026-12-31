import SignedCharge

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory13.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ} {p : ℝ → Ω → ℝ} {T : ℝ}

def weightedRate (p : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :=
  Real.exp (∫ u in Ioc 0 t, p u ω) * p t ω

/-- Undo a signed finite-variation factor multiplying a true martingale.
The forward and dual drifts can have either sign. -/
theorem untilt_mart (hT : 0 ≤ T) (hz : Martingale Z F P)
    {Y : ℝ → Ω → ℝ}
    (he : ∀ s ∈ Icc 0 T, ∀ᵐ ω ∂P, Y s ω =
      Real.exp (∫ u in Ioc 0 s, p u ω) * Z s.toNNReal ω)
    (hi : ∀ᵐ ω ∂P, IntegrableOn (fun u => p u ω) (Ioc 0 T))
    (hm : ∀ s ∈ Ioc 0 T, Measurable[F s.toNNReal] (weightedRate p s))
    (ha : Integrable (fun z : ℝ × Ω => weightedRate p z.1 z.2 * Z T.toNNReal z.2)
      ((volume.restrict (Ioc 0 T)).prod P)) :
    IntegrableOn (fun t => ∫ ω, Y t ω * p t ω ∂P) (Ioc 0 T) ∧
      (∫ t in Ioc 0 T, ∫ ω, Y t ω * p t ω ∂P) =
        (∫ ω, Y T ω ∂P) - ∫ ω, Y 0 ω ∂P := by
  let X := fun t ω => weightedRate p t ω * Z T.toNNReal ω
  have heq : (fun s => ∫ ω, X s ω ∂P) =ᵐ[volume.restrict (Ioc 0 T)]
      (fun s => ∫ ω, Y s ω * p s ω ∂P) := by
    filter_upwards [ha.prod_right_ae,ae_restrict_mem measurableSet_Ioc] with s hs hst
    refine (mart_pull hz (Real.toNNReal_mono hst.2) (hm s hst) hs).trans ?_
    apply integral_congr_ae
    filter_upwards [he s ⟨hst.1.le,hst.2⟩] with ω hw
    rw [hw,weightedRate]
    ring
  refine ⟨ha.integral_prod_left.congr heq,?_⟩
  have hb : Y T =ᵐ[P] fun ω => Z T.toNNReal ω + ∫ s in Ioc 0 T, X s ω := by
    filter_upwards [he T ⟨hT,le_rfl⟩,hi] with ω hw hω
    unfold X weightedRate
    rw [hw,integral_mul_const,signed_primitive hT hω]
    ring
  have h0 : Y 0 =ᵐ[P] Z 0 := by
    filter_upwards [he 0 ⟨le_rfl,hT⟩] with ω hw
    simpa using hw
  have hmart := hz.setIntegral_eq (show 0 ≤ T.toNNReal from bot_le) MeasurableSet.univ
  rw [setIntegral_univ,setIntegral_univ] at hmart
  have hX : Integrable (Function.uncurry X) ((volume.restrict (Ioc 0 T)).prod P) := ha
  rw [← integral_congr_ae heq,integral_congr_ae hb,integral_congr_ae h0,
    integral_integral_swap hX,integral_add (hz.integrable T.toNNReal)
      (show Integrable (fun ω => ∫ s in Ioc 0 T, X s ω) P from hX.integral_prod_right),hmart]
  ring

end Unified.Theory13.DC30
end
#check Unified.Theory13.DC30.untilt_mart
#print axioms Unified.Theory13.DC30.untilt_mart
