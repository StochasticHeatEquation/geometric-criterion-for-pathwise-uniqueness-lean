import R5Mask
import R5Marks
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open Unified.Gaussian Unified.Mild DotCMCompact.SignedMild
variable {A : Set Ω} {f : ℝ → ℝ} {ω : Ω} {S : Ω → FiniteMeasure (ℝ≥0 × ℝ)}

omit m in
theorem selected_equation {J L B : ℝ≥0 → Ω → ℝ} {d : Ω → ℝ}
    (hf : IsTest f) (t : ℝ≥0)
    (h : ω ∈ A → ∀ s, (X s ω).toMeasure ≤ (Y s ω).toMeasure)
    (hX : IntegrableOn (drift X f ω) (Ioc 0 (t:ℝ)) volume)
    (hY : IntegrableOn (drift Y f ω) (Ioc 0 (t:ℝ)) volume)
    (x : pair (X t ω) f = d ω + 1/2 * (∫ r in Ioc (0:ℝ) (t:ℝ), drift X f ω r) + J t ω)
    (y : pair (Y t ω) f = d ω + 1/2 * (∫ r in Ioc (0:ℝ) (t:ℝ), drift Y f ω r) + L t ω + B t ω)
    (hs : sourceTest S (block 0 t f) ω = A.indicator (B t) ω) :
    pair (selected A X Y t ω) f - pair (0 : State) f =
      1/2 * (∫ r in Ioc (0:ℝ) (t:ℝ),
        (drift (selected A X Y) f ω r - drift (0 : Paths.Process Ω) f ω r)) +
        A.indicator (fun w => L t w - J t w) ω + sourceTest S (block 0 t f) ω := by
  rw [selected_pair h t hf.1.continuous hf.2,selected_drift h t hf,hs]
  by_cases hω : ω ∈ A
  · simp only [indicator_of_mem hω]
    rw [x,y,integral_sub hY hX]
    ring
  simp [hω]

omit m in
theorem dilate_equation {h : ℝ≥0} (hh : 0 < h) (k x : ℝ) (hf : IsTest f)
    {g : State} {J B : ℝ} (t : ℝ≥0)
    (hi : IntegrableOn (drift X (Zoom.pullTest h x f) ω) (Ioc 0 ((h*t:ℝ≥0):ℝ)) volume)
    (e : pair (X (h*t) ω) (Zoom.pullTest h x f) =
      pair g (Zoom.pullTest h x f) +
      1/2 * (∫ r in Ioc (0:ℝ) ((h*t:ℝ≥0):ℝ),drift X (Zoom.pullTest h x f) ω r) + J + B) :
    IntegrableOn (drift (Zoom.process h k x X) f ω) (Ioc 0 (t:ℝ)) volume ∧
    pair (Zoom.process h k x X t ω) f = pair (Physical.focus h k x g) f +
      1/2 * (∫ r in Ioc (0:ℝ) (t:ℝ),drift (Zoom.process h k x X) f ω r) +
      (h:ℝ)^(-k-1/2) * J + (h:ℝ)^(-k-1/2) * B := by
  obtain ⟨ii,ei⟩ := Zoom.drift_change hh k x (X:=X) (w:=ω) hf t hi
  refine ⟨ii,?_⟩
  rw [ei,Zoom.process,Zoom.pair_change hh k x _ hf.1.continuous,
    Zoom.pair_change hh k x _ hf.1.continuous,e]
  ring

end DotCM.Fields
#check @DotCM.Fields.selected_equation
#print axioms DotCM.Fields.selected_equation
#check @DotCM.Fields.dilate_equation
#print axioms DotCM.Fields.dilate_equation
