import VariationKernel

/- Comparison by the shared part of two terminal measures. All costs
are evaluated on the weighted variation itself. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

variable {ν ξ η : FiniteMeasure ℝ}

theorem zoomMono (h : (η : Measure ℝ) ≤ ν) (s k x : ℝ) :
    (zoomState η s k x : Measure ℝ) ≤ zoomState ν s k x := by
  have p := Measure.map_mono h (show Measurable (fun z => (z-x)/Real.sqrt s) by fun_prop)
  exact fun E => mul_le_mul_right (p E) (ENNReal.ofReal (s^(-k-1/2)))

theorem sharedPart (a : (η : Measure ℝ) ≤ ν) (b : (η : Measure ℝ) ≤ ξ) :
    (variationState ν ξ : Measure ℝ) + (η : Measure ℝ) + (η : Measure ℝ) ≤
      (ν : Measure ℝ) + (ξ : Measure ℝ) := by
  have sub {μ : FiniteMeasure ℝ} (e : (η : Measure ℝ) ≤ μ) :
      ((μ : Measure ℝ).toSignedMeasure - (η : Measure ℝ).toSignedMeasure).totalVariation +
        (η : Measure ℝ) = μ := by
    rw [SignedMeasure.totalVariation,Measure.toJordanDecomposition_toSignedMeasure_sub,
      Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
      Measure.jordanDecompositionOfToSignedMeasureSub_negPart,Measure.sub_eq_zero_of_le e,
      add_zero,Measure.sub_add_cancel_of_le e]
  let A := (ν : Measure ℝ).toSignedMeasure
  let B := (ξ : Measure ℝ).toSignedMeasure
  let C := (η : Measure ℝ).toSignedMeasure
  have p : (A-B).totalVariation ≤ (A-C).totalVariation + (B-C).totalVariation := by
    simp only [SignedMeasure.totalVariation_eq_variation]
    nth_rw 1 [← sub_sub_sub_cancel_right A B C]
    exact VectorMeasure.variation_sub_le
  refine (add_le_add (add_le_add p le_rfl) le_rfl).trans_eq ?_
  rw [add_right_comm _ (B-C).totalVariation,add_assoc,sub a,sub b]

theorem sharedPrice (a : (η : Measure ℝ) ≤ ν) (b : (η : Measure ℝ) ≤ ξ) :
    spliceCost ν ξ ≤ heatMoment ν 128 + heatMoment ξ 128 - 2*heatMoment η 128 := by
  have i (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable (heatKernel 128) μ := by
    simpa only [zero_sub,heatKernel_neg] using!
      HeatStart.slice_integrable ⟨μ,inferInstance⟩ (show (0:ℝ)<128 by norm_num) 0
  have p := integral_mono_measure (sharedPart a b)
    (ae_of_all _ fun y => heatKernel_nonneg _ _) (i _)
  rw [integral_add_measure (i _) (i _),integral_add_measure (i _) (i _),
    integral_add_measure (i _) (i _)] at p
  unfold spliceCost heatMoment
  linarith

variable {S : Type*} [MeasurableSpace S] {Q : Measure S} {A B D : S → FiniteMeasure ℝ}

theorem sharedMeanPrice (ma : Measurable A) (mb : Measurable B) (md : Measurable D)
    (eq : Q.map B = Q.map A)
    (i : Integrable (fun w => heatMoment (A w) 128) Q)
    (le : ∀ᵐ w ∂Q, (D w : Measure ℝ) ≤ A w ∧ (D w : Measure ℝ) ≤ B w) :
    Integrable (fun w => spliceCost (A w) (B w)) Q ∧
      (∫ w, spliceCost (A w) (B w) ∂Q) ≤
       2*((∫ w, heatMoment (A w) 128 ∂Q) - ∫ w, heatMoment (D w) 128 ∂Q) := by
  have m := heatMomentMeas (show (0:ℝ) < 128 by norm_num)
  obtain ⟨j,e⟩ := replica m ma mb eq i
  have l : Integrable (fun w => heatMoment (D w) 128) Q := by
    refine i.mono' (m.comp md).aestronglyMeasurable ?_
    filter_upwards [le] with w hw
    rw [Real.norm_of_nonneg (heatMomentNonneg _ _)]
    apply integral_mono_measure hw.1 (ae_of_all _ fun y => heatKernel_nonneg _ _)
    simpa only [zero_sub,heatKernel_neg] using
      HeatStart.slice_integrable (A w) (show (0:ℝ)<128 by norm_num) 0
  have u := (i.add j).sub (l.const_mul 2)
  have p := le.mono fun _ hw => sharedPrice hw.1 hw.2
  have ic : Integrable (fun w => spliceCost (A w) (B w)) Q := by
    refine u.mono' (spliceMeas ma mb).aestronglyMeasurable ?_
    filter_upwards [p] with w hw
    exact (Real.norm_of_nonneg (heatMomentNonneg _ _)).trans_le hw
  refine ⟨ic,(integral_mono_ae ic u p).trans_eq ?_⟩
  rw [integral_sub' (i.add j) (l.const_mul _),integral_add' i j,integral_const_mul,e]
  ring

end CriticalGeometry
