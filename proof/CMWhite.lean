import CMCanon
import CMWalsh

/-! Original target white-noise-cell-translation-proof
statement SHA256 cfdeda59dd93af8b1f1bbc2b89b4a2f877e2c9237251a4db93953b9fe93146a5.
No translated equation, nonsingularity, filtration map or integral identity is assumed. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight
namespace DotCM
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}

namespace Canon
variable {E : Type*} [n : MeasurableSpace E]
  (W : WhiteNoise P F) (ν : Measure E) [IsProbabilityMeasure ν]

variable [F.IsRightContinuous] [F.IsComplete P]

/-- The fixed carrier has independent initial law ν and the full white law.
For no initial information take E=Unit. This holds for any L² direction. -/
theorem white_noise_cell_translation
    (φ : PlaneL) (_hφ : ‖φ‖ = 1)
    {H : ℝ≥0 → Sample W ν → ℝ → ℝ} (h : PredictableField (history W ν) H)
    (hl : LocallySquareIntegrable (law W ν) H) :
    let τ := T W ν φ
    let K := fun t ω => H t (τ ω)
    (∀ ω, start W ν (τ ω) = start W ν ω) ∧
    (∀ A ω, (driver W ν).value A (τ ω) =
      (driver W ν).value A ω + ∫ z in A.carrier, φ z ∂volume) ∧
    QuasiMeasurePreserving τ (law W ν) (law W ν) ∧
    (∀ s, @Measurable _ _ (history W ν s) (history W ν s) τ) ∧
    ∃ (k : PredictableField (history W ν) K) (l : LocallySquareIntegrable (law W ν) K),
      ∀ᵐ ω ∂law W ν, ∀ t : ℝ≥0,
        Real.sqrt 2 * localIntegral (driver W ν) h hl t (τ ω) =
          Real.sqrt 2 * localIntegral (driver W ν) k l t ω +
          Real.sqrt 2 * (∫ s in Ioc (0:ℝ) (t:ℝ), ∫ y : ℝ, K s.toNNReal ω y * φ (s,y)) := by
  have hq := qmp_T W ν φ
  have ha := past_T W ν φ
  refine ⟨start_T W ν φ,noise_T W ν φ,hq,ha,Unified.Couple.white_pred ha h,
    shift_local hq hl,?_⟩
  have he (A : NoiseSet) (ω : Sample W ν) :
      (driver W ν).value A (T W ν φ ω) = (driver W ν).value A ω + ⟪ind A,φ⟫ := rfl
  filter_upwards [local_shift (driver W ν) (measurable_T W ν φ) hq ha he h hl] with ω hw t
  exact (congrArg (Real.sqrt 2 * ·) (hw t)).trans (mul_add ..)

end Canon
end DotCM

#check @DotCM.Canon.white_noise_cell_translation
#print axioms DotCM.Canon.white_noise_cell_translation
