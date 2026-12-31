import Unified.Local16.HeatMean
import Unified.Local16.MeanMeasure

/-! The original filtration is kept fixed. Equality of the two finite
intensity measures yields all nonnegative Borel observations, even unbounded. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
  Unified.Stable Unified.Couple Unified.Mild Unified.Gaussian
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ : ℝ} {s T : ℝ≥0}
  [F.IsComplete P] [F.IsRightContinuous]

def heatBorel (t : ℝ) (f : ℝ → ℝ≥0∞) (y : ℝ) :=
  ∫⁻ z, f (Real.sqrt t * z + y) ∂gaussianReal 0 1

theorem heatBorel_meas (t : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (heatBorel t f) := by
  have hm : Measurable (fun z : ℝ × ℝ => Real.sqrt t * z.2 + z.1) := by fun_prop
  exact (hf.comp hm).lintegral_prod_right'

theorem heat_measurable (k : ℝ →ᵇ ℝ) (t : ℝ) : Measurable (heat k t) := by
  have h := (heat_cont k).measurable.comp (measurable_prodMk_left (x := t))
  exact h

set_option maxHeartbeats 600000 in
theorem heat_measure (ha : MeasurableSet A) (hA : Bornology.IsBounded A)
    (hξ : 0 < ξ) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hu : RootBound a P A ξ γ u)
    (hst : s < T) {B : Set Ω} (hB : MeasurableSet[F s] B) :
    meanMeasure (P.restrict B) (X T) =
      diffuse ((T:ℝ)-s) (meanMeasure (P.restrict B) (X s)) := by
  let t := (T:ℝ)-s
  have hme (r) : Measurable (X r) := (hx.paths.adapted r).mono (F.le r) le_rfl
  have hfin (r) : IsFiniteMeasure (meanMeasure (P.restrict B) (X r)) :=
    mean_finite (hme r) ((mass_martingale hA hx hu).integrable r).integrableOn
  let ρ := meanMeasure (P.restrict B) (X s)
  have : IsFiniteMeasure ρ := hfin s
  have : IsFiniteMeasure (meanMeasure (P.restrict B) (X T)) := hfin T
  have he : meanMeasure (P.restrict B) (X T) = diffuse t ρ := by
    apply Measure.ext_of_integral_eq_on_compactlySupported_nnreal
    intro g
    let k := g.toReal.toBoundedContinuousFunction
    have hn (x) : 0 ≤ k x := g.toReal_nonneg x
    have hi : Integrable k := g.toReal.integrable
    obtain ⟨ht,hs,he⟩ := heat_mean ha hξ hγ hg hx hu hst hi hB
    have hm := heat_measurable k t
    have hp (y) : 0 ≤ heat k t y := integral_nonneg (fun _ => hn _)
    simp_rw [← CompactlySupportedContinuousMap.toReal_apply g]
    change (∫ y, k y ∂meanMeasure (P.restrict B) (X T)) = ∫ y, k y ∂diffuse t ρ
    rw [diffuse_integral]
    exact (mean_integral (hme T) k.continuous.measurable hn k.norm_coe_le_norm
      ht.integrableOn).trans (he.trans (mean_integral (hme s) hm hp (heat_bound k t)
        hs.integrableOn).symm)
  exact he

end Unified.Local16
