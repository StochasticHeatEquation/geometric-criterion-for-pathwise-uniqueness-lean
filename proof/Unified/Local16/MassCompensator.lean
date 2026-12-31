import Unified.Local16.JumpFactor
import Unified.Local16.Full
import Unified.Local16.RatioPeak

/-! Finite-horizon compensator for the mass-biased regularized pair,
on the original filtration and the common marked Poisson random measure.
The relative jump multiplier is unbounded. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Couple
  Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} [F.IsComplete P] [F.IsRightContinuous]

theorem mass_compensator (ha : MeasurableSet A) (hA : Bornology.IsBounded A)
    (hξ : 0 < ξ) (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u)
    (hy : JumpEquation D (shifted A ξ γ) ν Y v) (hu : RootBound a P A ξ γ u)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0)
    {k : Ω × Point → ℝ} (hk : MarkedPredictable F k) (h01 : ∀ z, k z = 0 ∨ k z = 1) :
    (∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (k (ω,p)) ∂D.N ω ∂Bias.law P (ratio X Y d) T) =
      ∫⁻ ω, ∫⁻ p in before T,
        ENNReal.ofReal ((1 + p.2.2 * relative A ξ γ X Y u v ω p.1 p.2.1) * k (ω,p))
          ∂intensity a ∂Bias.law P (ratio X Y d) T := by
  have hb := jumpFactor_pred ha hx hy
  have hv := lower_root hξ hγ hx hy ho hu
  have hm := ratio_martingale hA hx hy hu hv d
  have hac : Bias.law P (ratio X Y d) T ≪ P := withDensity_absolutelyContinuous _ _
  refine full_compensation D hac hb T ?_ hk h01
  intro w
  have hw : MarkedPredictable F (fun z => jumpFactor A ξ γ X Y u v z * w.k z) :=
    Measurable.mul hb w.pred
  exact (w.optional_factor D hm (ratio_nonneg ho hd) (ratio_paths hx hy d)
    (ratio_peak hA hx hu ho hd T) (factor_support hA hξ hγ hx hy hu ho hd he T)
    (factor_atoms hξ hγ hx hy ho hd) hb).trans
      (mass_project_mean hA hξ hγ hx hy hu ho hd he T hw).symm

end Unified.Local16
