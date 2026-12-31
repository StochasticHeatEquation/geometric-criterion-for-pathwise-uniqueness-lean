import R10Switch
import DS5Natural
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Conv
open scoped Unified.Conv InnerProductSpace RealInnerProductSpace
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open G23.JointLaw (MarkedData MarkedLaw)
open Unified.Stable Group17.StableArray
open SHEUnified.Group22.PathReader (leftDensity)
attribute [local instance] Strong.cad_standard
variable {α : Stable.Index} [IsProbabilityMeasure P] (N : MarkedPRM α P F)
    [F.IsComplete P] [F.IsRightContinuous]
    {b : Strong.Fixed α.val} {ρ : Measure MarkedData} {K : Strong.Laws MarkedData}
    [IsMarkovKernel K] {r : Strong.Reader MarkedData} {s h : ℝ≥0} {x c : ℝ} {w : MarkedData → ℝ}
    {L : Set MarkedData} {T : MarkedData → MarkedData} {μ : Strong.State} {hh : 0 < h} {hc : 1 < c}
open DS5.Config (Sample probLaw driver)

open Unified.Gaussian Unified.Mild DotCMCompact.SignedMild
open Zoom.Jump (markUnit mark_unit_pos)

open DS5.First (selector)
open SHEClosed.Actual.Tight.Series (MarkedPath)
open scoped Classical

def lowRaw (α : Stable.Index) (t : ℝ≥0) (x ε h : ℝ) (ν : DS5.Config.Input) :=
  let A := intervalCell α t x ε h
  let d := h^(3/(2*α.val))
  let p := selector ν A
  ν A ≠ 0 ∧ DS5.Marks.cdf α ε (p.2.2/d) < 1/2

def newRaw (α : Stable.Index) (t : ℝ≥0) (x ε h : ℝ) (ν : DS5.Config.Input) :=
  let A := intervalCell α t x ε h
  let d := h^(3/(2*α.val))
  let p := selector ν A
  DS5.First.replace ν p (p.1,p.2.1,DS5.Marks.raiseMark α ε (p.2.2/d)*d)

def shiftOne (α : Stable.Index) (t : ℝ≥0) (x ε h : ℝ) :=
  DS5.Config.lift α (fun ν => if lowRaw α t x ε h ν then newRaw α t x ε h ν else ν)

theorem lifted_change (α : Stable.Index) (t : ℝ≥0) (x ε h : ℝ)
    (T : DS5.Config.Input → DS5.Config.Input)
    (replace : ∀ᵐ ν ∂DS5.Config.law α,
      (¬lowRaw α t x ε h ν → T ν = ν) ∧
      (lowRaw α t x ε h ν → T ν = newRaw α t x ε h ν)) :
    originalSwap α t x ε h (DS5.Config.lift α T) :=
  (DS5.Config.N_preserving α).quasiMeasurePreserving.ae replace

theorem shiftOne_equation (α : Stable.Index) (t : ℝ≥0) (x ε h : ℝ) :
    originalSwap α t x ε h (shiftOne α t x ε h) :=
  lifted_change α t x ε h _ (ae_of_all _ fun _ =>
    ⟨fun j => ite_eq_right j,fun j => ite_eq_left j⟩)

theorem shiftOne_order (α : Stable.Index) {b : Strong.Fixed α.val}
    (ha : RootAux.Admissible α.val γ) {t : ℝ≥0} {d : ℝ} (ht : d.toNNReal ≤ t)
    (hd : 0 < d) (x : ℝ) {ε : ℝ} (he : 0 < ε)
    {Y : Paths.Process (Sample α)} {v : Paths.Field (Sample α)}
    (sol : MarkedPath (driver α) b.scheme γ μ Y v) :
    ∀ᵐ z ∂probLaw α, ∀ u : ℝ≥0,
      (Y (t-d.toNNReal+d.toNNReal*u) z).toMeasure ≤
      (Y (t-d.toNNReal+d.toNNReal*u) (shiftOne α t x ε d z)).toMeasure :=
  switch_order α (b:=b) ha ht hd x he sol (shiftOne_equation α t x ε d)

end DotCM.Fields
#check @DotCM.Fields.lifted_change
#print axioms DotCM.Fields.lifted_change
#check @DotCM.Fields.shiftOne_equation
#print axioms DotCM.Fields.shiftOne_equation
#check @DotCM.Fields.shiftOne_order
#print axioms DotCM.Fields.shiftOne_order
