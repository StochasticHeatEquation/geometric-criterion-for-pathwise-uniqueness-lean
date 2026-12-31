import R5Local
import R5Pair
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open SHEUnified.Group22.PathReader (leftDensity)
open Unified.Gaussian Unified.Mild DotCMCompact.SignedMild
variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {A : Set Ω} {f : ℝ → ℝ}

def obs (b : Strong.Fixed a) (γ : ℝ) (u : Paths.Field Ω) (f : ℝ → ℝ) :=
  integrand 1 (amplitude b.scheme γ u) (fun p => f p.2)

theorem obs_good (hf : IsTest f) : Good (fun p => f p.2) := by
  obtain ⟨B,hB⟩ := hf.2.exists_bound_of_continuousOn (hf.1.continuous.continuousOn)
  refine ⟨hf.1.continuous.measurable.comp measurable_snd,max B 0,fun p => ?_⟩
  by_cases h : f p.2 = 0
  · simp [h]
  exact (hB p.2 (subset_tsupport f h)).trans (le_max_left _ _)

theorem obs_mask (b : Strong.Fixed a) (hA : MeasurableSet[F 0] A) (hf : IsTest f)
    (hv : PredictableField F (obs b γ v f)) (hu : PredictableField F (obs b γ u f))
    (iv : LocallySquareIntegrable P (obs b γ v f))
    (iu : LocallySquareIntegrable P (obs b γ u f))
    (g : WhiteInput W (Tail.window 0 1 (coeff A b γ u v))) :
    ∀ᵐ ω ∂P, ∀ t ≤ (1:ℝ≥0), g.noise t (fun p => f p.2) ω =
      A.indicator (fun w => Real.sqrt 2 * localIntegral W hv iv t w -
        Real.sqrt 2 * localIntegral W hu iu t w) ω := by
  have hg := obs_good hf
  have he : ∀ s ∈ Ioc (0:ℝ≥0) 1, ∀ ω y,
      testedCoeff (Tail.window 0 1 (coeff A b γ u v)) (fun p => f p.2) s ω y =
      A.indicator (fun w => obs b γ v f s w y - obs b γ u f s w y) ω := by
    intro s hs ω y
    by_cases hω : ω ∈ A <;>
      simp [testedCoeff,Tail.window,hs,coeff,Tail.mask,hω,obs,slopeTerm,integrand,mul_sub]
  filter_upwards [local_mask_sub W hv hu (g.testPred hg) hA iv iu (g.testLocal hg) he] with ω hω
  intro t ht
  rw [WhiteInput.noise,dite_eq_left hg,hω t ht]
  by_cases hw : ω ∈ A <;> simp [hw,mul_sub]

end DotCM.Fields
#check @DotCM.Fields.obs_good
#print axioms DotCM.Fields.obs_good
#check @DotCM.Fields.obs_mask
#print axioms DotCM.Fields.obs_mask
