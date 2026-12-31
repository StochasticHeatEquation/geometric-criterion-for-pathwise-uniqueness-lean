import DS5GateMarkedResponse09
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Zoom
open Unified.Local17.Physical (powerIndex focus)
open G23.JointLaw (MarkedData MarkedLaw)
open Unified.Stable
open Group17.StableArray (fullArray futureArray)
open Group17.StableArray (startQ stopQ)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open DS5.Accepted (marked_reg)
open scoped NNReal ENNReal Unified.Conv Topology
namespace DS5.Gate09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 3300000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {γ ξ h : ℝ} {r : ℝ≥0} {i : Stable.Index}
    {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : State} {ρ : Measure MarkedData} {K : Laws MarkedData}
    [IsMarkovKernel K] {f : Reader MarkedData} {g : Ω → State}

open Unified.Gaussian Unified.Mild SHEG14.SignedMild
open DS5
open DS5.Moments (markBox spaceBox timeBox amp amp_eq amp_bounds)
open DS5.Box (branch output)
open DS5.Edited (Change Past step impulse test regular_test)
open DS5.First (loc site old present τ)
open scoped Classical
variable {D : MarkedPRM i P F} {A : Set ℝ} {ε : ℝ} {θ : Ω → Ω}
    {C : Set Ω} {τ' : Ω → ℝ≥0}
open Unified.Theory15.AfterCut (slab)
open SHEUnified.Group11
open Unified.Theory10 Unified.Couple.Lip
open scoped RealInnerProductSpace
variable {v : Paths.Field Ω} {Y : Paths.Process Ω} {b : ℝ≥0 → Ω → ℝ → ℝ}
    {S : Ω → FiniteMeasure (ℝ≥0 × ℝ)}

open SHEUnified.Group19
open SHEUnified.Group11.Source (marked)
theorem focus_order {m n : State} (r k x : ℝ) (h : m.toMeasure ≤ n.toMeasure) :
    (focus r k x m).toMeasure ≤ (focus r k x n).toMeasure := by
  change ENNReal.ofReal (r^(-k-1/2)) • m.toMeasure.map (fun z => (z-x)/Real.sqrt r) ≤
    ENNReal.ofReal (r^(-k-1/2)) • n.toMeasure.map (fun z => (z-x)/Real.sqrt r)
  refine Measure.le_iff.mpr fun A ha => ?_
  rw [Measure.smul_apply,Measure.smul_apply,Measure.map_apply (by fun_prop) ha,
    Measure.map_apply (by fun_prop) ha]
  exact mul_le_mul_right (h _) _

theorem physical_marked_response (D : MarkedPRM i P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ)
    (reg : Fixed i.val) (sol : MarkedPath D reg.scheme γ μ X u)
    (he : 0 < ε) (ha : spaceBox ⊆ (fun y => x+Real.sqrt r*y) ⁻¹' reg.A)
    (sh : Raise (normalizedMarks D s hr x) ε θ)
    (ord : ∀ᵐ z ∂P, ∀ t ≤ (1:ℝ≥0),
      (X (s+r*t) z).toMeasure ≤ (X (s+r*t) (θ z)).toMeasure) :
    let k := powerIndex i.val γ
    let N := normalizedMarks D s hr x
    let a := normalizedFixed (i:=i) reg hr k x
    let U := scaledU s r k x u
    let Y := scaledX s r k x X
    let v := fun t z => U t (θ z)
    let b := markGap a.A a.ξ γ U θ
    let R := inc Y (fun t z => Y t (θ z))
    let edit := Mass.marked N ε a.ξ γ U
    ∃ (ms : Measurable edit) (J : ℝ≥0 → Ω → ℝ) (M : ℝ≥0 → Ω → Conv.Space),
      let S := boxed edit ms
      Response P (Shift.filtration (τ:=fun _ => s/r) (at_stop (Local17.Zoom.changed F hr) (s/r)))
        i.val γ S R (gapDensity v U) b J M ∧
      Compensated N (markedSlice (fun z t y => b t z y) 0 1 univ) J ∧
      Tail.Jump Conv.basis N (Pair.heat 1 b) 0 1 univ M ∧
      (∀ {t : ℝ≥0}, t ≤ 1 → ∀ {φ : ℝ → ℝ}, IsTest φ →
        ∃ I, Compensated N (marked b 1 (block 0 t φ)) I ∧
          ∀ᵐ z ∂P, IntegrableOn (drift R φ z) (Ioc (0:ℝ) (t:ℝ)) volume ∧
            pair (R t z) φ = 1/2 * (∫ y in Ioc (0:ℝ) (t:ℝ), drift R φ z y)
              + (I 1 z + ∫ q, block 0 t φ q ∂S z)) ∧
      (∀ᵐ z ∂P, ∀ t ≤ (1:ℝ≥0), X (s+r*t) (θ z) = X (s+r*t) z + lift r k x (R t z)) := by
  intro k N a U Y v b R edit
  have h := physical_jump_diff D s hr x reg sol he ha sh
  have hn := (div_nonneg zero_le_one (zero_lt_one.trans i.property.1).le).trans sol.range.1
  have hy : ∀ᵐ z ∂P, ∀ t ≤ (1:ℝ≥0), (Y t z).toMeasure ≤ (Y t (θ z)).toMeasure :=
    ord.mono fun _ e t ht => focus_order r k x (e t ht)
  obtain ⟨ms,J,M,res,j,m,weak,split⟩ := marked_response a hn sol.range.2.le h hy
  exact ⟨ms,J,M,res,j,m,weak,marked_restore s hr k x split⟩

#print axioms focus_order
#print axioms physical_marked_response
end DS5.Gate09
