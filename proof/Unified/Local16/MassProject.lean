import Unified.Local16.Projection
import Unified.Local16.Relative
import Unified.Local16.Campbell

/-! Projection of the mass likelihood on the deterministic compensator,
using absence of each fixed atom under the original law. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} [F.IsComplete P]

theorem ratio_fixed (hξ : 0 < ξ) (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ s, (Y s ω : Measure ℝ) ≤ (X s ω : Measure ℝ)) (d : ℝ)
    (t : ℝ≥0) (ht : 0 < t) :
    ∀ᵐ ω ∂P, Function.leftLim (fun r => ratio X Y d r ω) t = ratio X Y d t ω := by
  have hz := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a t)
  filter_upwards [ordered_mass_jumps hξ hγ hx hy ho,hz,ratio_paths hx hy 1] with ω hw h hc
  have hk : IsCadlag (massDifference X Y ω) := by simpa only [ratio,div_one] using hc
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have he := sub_eq_zero.mp (hw.2.1 t ht (fun p hp =>
    measure_mono_null (singleton_subset_iff.mpr hp) h))
  rw [leftLim_eq_of_tendsto (f := fun r => ratio X Y d r ω)
    ((hk.tendsto_nhdsLT_leftLim t).div_const d),← he,ratio]

theorem mass_project_mean [F.IsRightContinuous]
    (hA : Bornology.IsBounded A) (hξ : 0 < ξ) (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (hu : RootBound a P A ξ γ u)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0)
    {k : Ω × Point → ℝ} (hk : MarkedPredictable F k) :
    (∫⁻ ω, ∫⁻ p in Laplace.before T, ENNReal.ofReal (k (ω,p)) ∂intensity a
      ∂Bias.law P (ratio X Y d) T) =
      ∫⁻ ω, ∫⁻ p in Laplace.before T,
        ENNReal.ofReal (Bias.leftWeight (ratio X Y d) (ω,p)) *
        ENNReal.ofReal (k (ω,p)) ∂intensity a ∂P :=
  Bias.project_mean a (ratio_martingale hA hx hy hu (lower_root hξ hγ hx hy ho hu) d)
    (ratio_nonneg ho hd) (ratio_initial hx hy hd he) (ratio_paths hx hy d)
    (ratio_fixed hξ hγ hx hy ho d) hk T

end Unified.Local16
