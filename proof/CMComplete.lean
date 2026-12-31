import CMInitial
import CMCorrection

/-! The canonical input has the prescribed initial law, has the full
white-noise law, and has independent coordinates (noise,initial element).
The correction is absolutely integrable on all finite strips. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight
namespace DotCM.Canon
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {E : Type*} [n : MeasurableSpace E]
    (W : WhiteNoise P F) (ν : Measure E) [IsProbabilityMeasure ν]
    [F.IsRightContinuous] [F.IsComplete P]

theorem initial_law : MeasurePreserving (start W ν) (law W ν) ν := by
  refine ⟨(input_meas W ν).snd,?_⟩
  ext A hA
  have hm : Measurable (start W ν) := (input_meas W ν).snd
  rw [Measure.map_apply hm hA,full_measure W ν (hm hA)]
  change (P.prod ν) (Prod.snd ⁻¹' A) = ν A
  exact (measurePreserving_snd (μ:=P) (ν:=ν)).measure_preimage hA.nullMeasurableSet

theorem noise_law : MeasurePreserving (totalWhite (driver W ν)) (law W ν)
    (P.map (totalWhite W)) := by
  refine ⟨total_meas _,?_⟩
  ext A hA
  rw [Measure.map_apply (total_meas _) hA,full_measure W ν (total_meas _ hA)]
  change (P.prod ν) (Prod.fst ⁻¹' (totalWhite W ⁻¹' A)) = P.map (totalWhite W) A
  rw [Measure.map_apply (total_meas W) hA]
  exact (measurePreserving_fst (μ:=P) (ν:=ν)).measure_preimage ((total_meas W) hA).nullMeasurableSet

theorem white_noise_cell_translation_full
    (φ : PlaneL) (hφ : ‖φ‖ = 1)
    {H : ℝ≥0 → Sample W ν → ℝ → ℝ} (h : PredictableField (history W ν) H)
    (hl : LocallySquareIntegrable (law W ν) H) :
    let τ := T W ν φ
    let K := fun t ω => H t (τ ω)
    MeasurePreserving (start W ν) (law W ν) ν ∧
    MeasurePreserving (totalWhite (driver W ν)) (law W ν) (P.map (totalWhite W)) ∧
    IndepFun (totalWhite (driver W ν)) (start W ν) (law W ν) ∧
    (∀ ω, start W ν (τ ω) = start W ν ω) ∧
    (∀ A ω, (driver W ν).value A (τ ω) =
      (driver W ν).value A ω + ∫ z in A.carrier, φ z ∂volume) ∧
    QuasiMeasurePreserving τ (law W ν) (law W ν) ∧
    (∀ s, @Measurable _ _ (history W ν s) (history W ν s) τ) ∧
    ∃ (k : PredictableField (history W ν) K) (l : LocallySquareIntegrable (law W ν) K),
      ∀ᵐ ω ∂law W ν, Continuous (directionIntegral φ K ω) ∧ ∀ t : ℝ≥0,
        IntegrableOn (fun z : Plane => K z.1.toNNReal ω z.2 * φ z)
          (Prod.fst ⁻¹' Ioc (0:ℝ) (t:ℝ)) volume ∧
        Real.sqrt 2 * localIntegral (driver W ν) h hl t (τ ω) =
          Real.sqrt 2 * localIntegral (driver W ν) k l t ω +
          Real.sqrt 2 * (∫ s in Ioc (0:ℝ) (t:ℝ), ∫ y : ℝ, K s.toNNReal ω y * φ (s,y)) := by
  obtain ⟨hs,hn,hq,ha,k,l,he⟩ := white_noise_cell_translation W ν φ hφ h hl
  refine ⟨initial_law W ν,noise_law W ν,initial_indep _ (start_past W ν 0),hs,hn,hq,ha,k,l,?_⟩
  filter_upwards [direction_local φ k l,he] with ω hi hw
  exact ⟨hi.2,fun t => ⟨hi.1 t,hw t⟩⟩

end DotCM.Canon
#check @DotCM.Canon.white_noise_cell_translation_full
#print axioms DotCM.Canon.white_noise_cell_translation_full
