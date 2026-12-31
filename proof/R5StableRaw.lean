import R5Equation
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open Unified.Stable Unified.Gaussian Unified.Mild DotCMCompact.SignedMild
variable {α : Stable.Index} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM α P F} {A : Set Ω} {S : Ω → FiniteMeasure (ℝ≥0 × ℝ)}

theorem stable_raw (b : Strong.Fixed α.val) (hA : MeasurableSet[F 0] A)
    (ho : ∀ᵐ ω ∂P, ω ∈ A → ∀ t, (X t ω).toMeasure ≤ (Y t ω).toMeasure)
    (hX : ∀ f, IsTest f → ∃ I, Compensated D
      (fun z => markField 1 (amplitude b.scheme γ u) f z.1 z.2) I ∧
      ∀ᵐ ω ∂P, ∀ t ≤ (1:ℝ≥0), IntegrableOn (drift X f ω) (Ioc 0 (t:ℝ)) volume ∧
        pair (X t ω) f = pair (X 0 ω) f +
          1/2 * (∫ r in Ioc (0:ℝ) (t:ℝ),drift X f ω r) + (I t ω - I 0 ω))
    (hY : ∀ f, IsTest f → ∃ J, Compensated D
      (fun z => markField 1 (amplitude b.scheme γ v) f z.1 z.2) J ∧
      ∀ᵐ ω ∂P, ω ∈ A → ∀ t ≤ (1:ℝ≥0), IntegrableOn (drift Y f ω) (Ioc 0 (t:ℝ)) volume ∧
        pair (Y t ω) f = pair (X 0 ω) f +
          1/2 * (∫ r in Ioc (0:ℝ) (t:ℝ),drift Y f ω r) + (J t ω - J 0 ω) +
          sourceTest S (block 0 t f) ω)
    (hoff : ∀ᵐ ω ∂P, ω ∉ A → S ω = 0) :
    WeakSigned D (coeff A b γ u v) (selected A X Y) 0 S := by
  intro f hf
  obtain ⟨I,i,hx⟩ := hX f hf
  obtain ⟨J,j,hy⟩ := hY f hf
  refine ⟨_,mark_mask b hA j i,?_⟩
  filter_upwards [ho,hx,hy,hoff] with ω hω x y hz
  intro t ht
  simp only [min_eq_right ht,zero_min]
  by_cases hw : ω ∈ A
  swap
  · simp [selected,hw,drift,sourceTest,hz hw]
  specialize y hw
  refine selected_equation (J:=fun t w => I t w - I 0 w)
    (L:=fun t w => J t w - J 0 w) (B:=fun t => sourceTest S (block 0 t f))
    (d:=fun w => pair (X 0 w) f) hf t hω (x t ht).1 (y t ht).1 (x t ht).2 (y t ht).2 ?_
  rw [indicator_of_mem hw]

end DotCM.Fields
#check @DotCM.Fields.stable_raw
#print axioms DotCM.Fields.stable_raw
