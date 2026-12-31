import Unified.DotTakeover.Halfline.HalflineMarginal
import Actual.WeakExistence
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Takeover SHEClosed.Actual.Takeover.Halfline SHEClosed.Actual.Takeover.Unsmoothed
open SHEClosed.Actual.Limit SHEClosed.Actual.Driven SHEClosed.Actual.Slice
open SheTheorem Unified.Stable SHEClosed.Actual.PathSpace
open SHEClosed.Actual.Tight
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace SHEClosed.Actual.Takeover.Halfline.Marginal
attribute [local instance] measure_borel measure_countable
variable {α : Unified.Stable.Index} {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ}
    (σ : FiniteMeasure ℝ) (hn : 2 ≤ n) {γ : ℝ} {H : Set ℝ} {d : ℝ} {t : ℝ≥0}

/-- The prescribed marginal is the joint law of a path section with its selected
array on the canonical source. The coupling space carries only those observables. -/
theorem halfline_mark_loss_stable_canonical (side : H = Ioi d ∨ H = Iio d) (hg : 1/(α.val:ℝ) ≤ γ) (hg' : γ < 1) (ht : 0 < t)
    {U V : Paths.Process Ξ} {A A' : Ξ → Measure Point}
    (mu : Measurable (U t)) (mv : Measurable (V t)) (ma : Measurable A) (ma' : Measurable A')
    (hu : Q.map (fun ξ => (U t ξ,A ξ)) = (sourceLaw α).map (fun ω => (
      rawPath (madeDriver α) (truncated α (by omega : 0 < n)) σ (Scheme.power (α:=α.val)) (by omega) (stable_range α hg hg') t ω,
      Driven.observed (madeDriver α) (truncated α (by omega : 0 < n)) ω)))
    (hv : Q.map (fun ξ => (V t ξ,A' ξ)) = (sourceLaw α).map (fun ω => (
      rawPath (madeDriver α) (truncated α (by omega : 0 < n)) σ (Scheme.power (α:=α.val)) (by omega) (stable_range α hg hg') t ω,
      Driven.observed (madeDriver α) (truncated α (by omega : 0 < n)) ω)))
    (hc : ∀ᵐ ξ ∂Q, (A ξ).restrict (spatialSide H) = (A' ξ).restrict (spatialSide H))
    {g : ℝ → ℝ} {B : ℝ} (mg : Measurable g) (pg : ∀ x, 0 ≤ g x) (bg : ∀ x, g x ≤ B) :
    (∫ ξ, ∫ x, g x ∂((U t ξ : Measure ℝ).toSignedMeasure - (V t ξ : Measure ℝ).toSignedMeasure).totalVariation ∂Q) ≤
      2 * ((∫ y, Pfree t g y ∂σ) - ∫ y, Pkilled H d t (H.indicator g) y ∂restrictStart σ H) :=
  halfline_mark_loss_stable_law (madeDriver α) σ hn side hg hg' ht mu mv ma ma' hu hv hc mg pg bg

/-- The prescribed marginal is the joint law of a path section with its selected
array on the canonical source. The coupling space carries only those observables. -/
theorem halfline_mark_loss_gaussian_canonical (side : H = Ioi d ∨ H = Iio d) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (ht : 0 < t)
    {U V : Paths.Process Ξ} {A A' : Ξ → Measure Point}
    (mu : Measurable (U t)) (mv : Measurable (V t)) (ma : Measurable A) (ma' : Measurable A')
    (hu : Q.map (fun ξ => (U t ξ,A ξ)) = (sourceLaw auxiliaryIndex).map (fun ω => (
      rawPath (madeDriver auxiliaryIndex) (atomic auxiliaryIndex (by omega : 0 < n)) σ (Scheme.power (α:=2)) (by omega) (white_range hg hg') t ω,
      Driven.observed (madeDriver auxiliaryIndex) (atomic auxiliaryIndex (by omega : 0 < n)) ω)))
    (hv : Q.map (fun ξ => (V t ξ,A' ξ)) = (sourceLaw auxiliaryIndex).map (fun ω => (
      rawPath (madeDriver auxiliaryIndex) (atomic auxiliaryIndex (by omega : 0 < n)) σ (Scheme.power (α:=2)) (by omega) (white_range hg hg') t ω,
      Driven.observed (madeDriver auxiliaryIndex) (atomic auxiliaryIndex (by omega : 0 < n)) ω)))
    (hc : ∀ᵐ ξ ∂Q, (A ξ).restrict (spatialSide H) = (A' ξ).restrict (spatialSide H))
    {g : ℝ → ℝ} {B : ℝ} (mg : Measurable g) (pg : ∀ x, 0 ≤ g x) (bg : ∀ x, g x ≤ B) :
    (∫ ξ, ∫ x, g x ∂((U t ξ : Measure ℝ).toSignedMeasure - (V t ξ : Measure ℝ).toSignedMeasure).totalVariation ∂Q) ≤
      2 * ((∫ y, Pfree t g y ∂σ) - ∫ y, Pkilled H d t (H.indicator g) y ∂restrictStart σ H) :=
  halfline_mark_loss_gaussian_law (madeDriver auxiliaryIndex) σ hn side hg hg' ht mu mv ma ma' hu hv hc mg pg bg

end SHEClosed.Actual.Takeover.Halfline.Marginal
