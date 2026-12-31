import CMRead

/-! Compatibility at the initial cut. Full noise records are independent of
every F₀-measurable element. Countably many rational rectangles suffice.
 -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight
open Unified
namespace DotCM
open Canon
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)

theorem code_future : Measurable[futureNoise W.value 0] (Couple.whiteCode W) := by
  have hc (i : Couple.WhiteIndex) :
      Measurable[futureNoise W.value 0] (W.value (Couple.whiteRect i)) := by
    apply Measurable.of_comap_le
    exact le_iSup (fun B : {B : NoiseSet // ∀ z ∈ B.carrier, ((0:ℝ≥0):ℝ) < z.1} =>
      MeasurableSpace.comap (W.value B.val) inferInstance)
      ⟨Couple.whiteRect i, fun _ h => lt_of_le_of_lt
        ((i.1:ℝ).toNNReal.coe_nonneg) h.1.1⟩
  let : MeasurableSpace Ω := futureNoise W.value 0
  exact Measurable.of_eval hc

theorem initial_indep {E : Type*} [MeasurableSpace E] {g : Ω → E}
    (hg : Measurable[F 0] g) : IndepFun (totalWhite W) g P := by
  have hm : Measurable[Couple.whiteInput W] (totalWhite W) := by
    have hv := Couple.whiteInput_value W
    let : MeasurableSpace Ω := Couple.whiteInput W
    exact Measurable.of_eval hv
  change Indep (MeasurableSpace.comap (totalWhite W) inferInstance)
    (MeasurableSpace.comap g inferInstance) P
  rw [Indep_iff]
  intro A B hA hB
  obtain ⟨C,hC,e⟩ := Couple.whiteCode_complete W A (hm.comap_le _ hA)
  have he : A ∩ B =ᵐ[P] C ∩ B := e.inter (by rfl)
  rw [measure_congr he,measure_congr e]
  exact (Indep_iff ..).mp (W.future 0).symm C B ((code_future W).comap_le _ hC) (hg.comap_le _ hB)

theorem map_probability {E : Type*} [MeasurableSpace E] {g : Ω → E}
    (hg : Measurable g) : IsProbabilityMeasure (P.map g) := by
  refine ⟨?_⟩
  rw [Measure.map_apply hg MeasurableSet.univ,preimage_univ,measure_univ]

end DotCM
#print axioms DotCM.initial_indep
