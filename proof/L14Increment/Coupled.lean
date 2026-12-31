import L14Increment.FiniteOrder
import L14Increment.WhiteLayer
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}


variable [F.IsComplete P]

def Pair (J : Band a k α) (D : MarkedPRM a P F) (μ ν : FiniteMeasure ℝ)
    (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1) (T : ℝ≥0) (p : Control F) : Prop :=
  let E := adaptiveDriver D J.pos J.ord k T p.property
  let b := SHEClosed.Conditional.Scheme.power (α:=α)
  let u := stage D J.layer μ b hk hg
  let x := stage E J.layer ν b hk hg
  (∀ᵐ ω ∂P, ∀ t y, p.val t ω y = ratio α γ k u t ω y (x t ω y)) ∧
  (∀ᵐ ω ∂P, ∀ t, 0 < t → t ≤ T → ∀ y, u t ω y ≤ x t ω y) ∧
  Limit.StageEq P μ k (observed D J.layer) (Limit.select J.layer (intensity a)) b γ u ∧
  Limit.StageEq P ν k (observed E J.layer) (Limit.select J.layer (intensity a)) b γ x

theorem paired (J : Band a k α) (D : MarkedPRM a P F)
    (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1) (ha : 0 < α)
    (hm : μ.toMeasure ≤ ν.toMeasure) (T : ℝ≥0) :
    ∃ p : Control F, Pair J D μ ν hk hg T p := by
  let b := SHEClosed.Conditional.Scheme.power (α:=α)
  let u := stage D J.layer μ b hk hg
  obtain ⟨p,h⟩ := feedback D J.layer ν b hk hg J.pos J.ord T (ratio α γ k u)
    (fun _ hx => ratio_pred _ _ _ (stage_pred D J.layer μ b hk hg) hx)
  let E := adaptiveDriver D J.pos J.ord k T p.property
  exact ⟨p,h,finite_order J D hk hg ha hm p T h,
    stage_weak D J.layer μ b hk hg,stage_weak E J.layer ν b hk hg⟩

open Local17.Physical Tight

def source : Option Stable.Index → Stable.Index
  | none => auxiliaryIndex
  | some a => a

def originalBand (hk : 1 < k) : (i : Option Stable.Index) → Band (source i) k (orderedAlpha i)
  | none => Band.white auxiliaryIndex hk
  | some a => Band.stable a (by omega)

theorem finite_coupling (i : Option Stable.Index) (hk : 1 < k)
    (hg : γ ∈ Icc (0:ℝ) 1) (ν δ : FiniteMeasure ℝ) (T : ℝ≥0) :
    ∃ p : Control (sourceFiltration (source i)),
    Pair (originalBand hk i) (madeDriver (source i)) ν (ν+δ) (by omega) hg T p := by
  have h : 0 < orderedAlpha i := by
    cases i with
    | none => exact zero_lt_two
    | some a => exact zero_lt_one.trans a.property.1
  exact paired _ _ _ _ h (by rw [FiniteMeasure.toMeasure_add]; exact Measure.le_add_right le_rfl) _

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.paired
#print axioms SHEUnified.L14Increment.finite_coupling
