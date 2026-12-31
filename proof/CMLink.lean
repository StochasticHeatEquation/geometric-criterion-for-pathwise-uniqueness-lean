import CMSource
import CMCorrection
import CMInitial

/-! Compatibility at the initial cut. Full noise records are independent of
every F₀-measurable element. Countably many rational rectangles suffice.
The law of the start and its independence do not have to be supplied. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight
open Unified
namespace DotCM
open Canon
open SHEUnified.Group22.PathReader (leftDensity)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)

variable [F.IsComplete P] [F.IsRightContinuous] {g : Ω → FiniteMeasure ℝ} {ξ γ : ℝ}

/-- OrdinarySolution is precisely the ordinary random-start input, before
translation. For the output we include finiteness of the real drift. -/
theorem gaussian_translated_source_given
    (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1) (hg : Measurable[F 0] g)
    (Φ : SolutionMap) (hΦ : Measurable (Function.uncurry Φ))
    (h : letI : IsProbabilityMeasure (P.map g) :=
          map_probability (hg.mono (F.le 0) le_rfl)
         OrdinarySolution (driver W (P.map g)) ξ γ (start W (P.map g)) (ordinary W (P.map g) Φ))
    (B : NoiseSet) (hB : 0 < volume.real B.carrier) :
    let U := translated W g Φ B
    ‖unitCell B‖ = 1 ∧
    Shift.RandomPaths P F 2 g U (leftDensity U) ∧
    ∀ f, Gaussian.IsTest f →
      ∃ (p : PredictableField F (tested ξ γ U f))
        (l : LocallySquareIntegrable P (tested ξ γ U f)),
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
          Integrable f (g ω : Measure ℝ) ∧ Integrable f (U t ω : Measure ℝ) ∧
          Integrable (deriv (deriv f)) (U t ω : Measure ℝ) ∧
          IntegrableOn (Gaussian.drift U f ω) (Ioc 0 (t:ℝ)) volume ∧
          IntegrableOn (fun z : Plane =>
            tested ξ γ U f z.1.toNNReal ω z.2 * unitCell B z)
            (Prod.fst ⁻¹' Ioc (0:ℝ) (t:ℝ)) volume ∧
          Gaussian.pair (U t ω) f = Gaussian.pair (g ω) f +
            (1/2:ℝ) * (∫ s in Ioc (0:ℝ) (t:ℝ), Gaussian.drift U f ω s) +
            Real.sqrt 2 * localIntegral W p l t ω +
            Real.sqrt 2 * (∫ s in Ioc (0:ℝ) (t:ℝ),
              ∫ y : ℝ, tested ξ γ U f s.toNNReal ω y * unitCell B (s,y)) := by
  have : IsProbabilityMeasure (P.map g) :=
    map_probability (hg.mono (F.le 0) le_rfl)
  obtain ⟨hn,hr,he⟩ := gaussian_translated_source W (P.map g) hξ hγ hg rfl
    (initial_indep W hg) Φ hΦ h B hB
  refine ⟨hn,hr,fun f hf => ?_⟩
  obtain ⟨p,l,hd⟩ := he f hf
  refine ⟨p,l,?_⟩
  filter_upwards [hd,direction_local (unitCell B) p l] with ω eq hi t
  obtain ⟨h1,h2,h3,h4,h5⟩ := eq t
  exact ⟨h1,h2,h3,h4,hi.1 t,h5⟩

end DotCM
#check @DotCM.gaussian_translated_source_given
#print axioms DotCM.initial_indep
#print axioms DotCM.gaussian_translated_source_given
