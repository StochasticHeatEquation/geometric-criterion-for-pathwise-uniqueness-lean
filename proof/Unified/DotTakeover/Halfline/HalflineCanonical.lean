import Unified.DotTakeover.Halfline.HalflineSelected
open Filter Set MeasureTheory Unified Unified.Mild SheTheorem SHEClosed.Conditional SHEClosed.Joint
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Takeover.Halfline
open Group15V2.Halfline Stable Driven Unsmoothed SHEClosed.Actual.Limit SHEClosed.Actual.Slice PathSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F F' : Filtration ℝ≥0 m} [F.IsComplete P] [F'.IsComplete P]
    {α : Index} {n : ℕ} (D : MarkedPRM α P F) (E : MarkedPRM α P F')
    (σ : FiniteMeasure ℝ) {γ : ℝ} (hn : 2 ≤ n)
    {H : Set ℝ} {d : ℝ} (side : H = Ioi d ∨ H = Iio d)
    {t : ℝ≥0} (ht : 0 < t) {g : ℝ → ℝ} {B : ℝ}
    (mg : Measurable g) (pg : ∀ x, 0 ≤ g x) (bg : ∀ x, g x ≤ B)

include side ht mg pg bg in
theorem halfline_mark_loss_stable (hg : 1/α.val ≤ γ) (hg' : γ < 1)
    (hc : let L := truncated α (by omega : 0 < n)
          ∀ᵐ ω ∂P, (observed D L ω).restrict (spatialSide H) = (observed E L ω).restrict (spatialSide H)) :
    let L := truncated α (by omega : 0 < n)
    let U := rawPath D L σ (SHEClosed.Conditional.Scheme.power (α:=α.val)) (by omega) (stable_range α hg hg')
    let V := rawPath E L σ (SHEClosed.Conditional.Scheme.power (α:=α.val)) (by omega) (stable_range α hg hg')
    (∫ ω, ∫ x, g x ∂((U t ω : Measure ℝ).toSignedMeasure - (V t ω : Measure ℝ).toSignedMeasure).totalVariation ∂P) ≤
      2 * ((∫ y, Pfree t g y ∂σ) - ∫ y, Pkilled H d t (H.indicator g) y ∂restrictStart σ H) :=
  halfline_mark_loss_selected D E (truncated α (by omega)) σ (by omega)
    (stable_range α hg hg') side ⟨α.property.1,α.property.2.le,hg,hg'⟩ hc ht mg pg bg

include side ht mg pg bg in
theorem halfline_mark_loss_gaussian (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hc : let L := atomic α (by omega : 0 < n)
          ∀ᵐ ω ∂P, (observed D L ω).restrict (spatialSide H) = (observed E L ω).restrict (spatialSide H)) :
    let L := atomic α (by omega : 0 < n)
    let U := rawPath D L σ (SHEClosed.Conditional.Scheme.power (α:=2)) (by omega) (white_range hg hg')
    let V := rawPath E L σ (SHEClosed.Conditional.Scheme.power (α:=2)) (by omega) (white_range hg hg')
    (∫ ω, ∫ x, g x ∂((U t ω : Measure ℝ).toSignedMeasure - (V t ω : Measure ℝ).toSignedMeasure).totalVariation ∂P) ≤
      2 * ((∫ y, Pfree t g y ∂σ) - ∫ y, Pkilled H d t (H.indicator g) y ∂restrictStart σ H) :=
  halfline_mark_loss_selected D E (atomic α (by omega)) σ (by omega)
    (white_range hg hg') side ⟨by norm_num,le_rfl,hg,hg'⟩ hc ht mg pg bg

#print axioms halfline_mark_loss_stable
#print axioms halfline_mark_loss_gaussian
end SHEClosed.Actual.Takeover.Halfline
