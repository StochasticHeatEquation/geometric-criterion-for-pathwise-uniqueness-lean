import G19OriginalOrdered
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

open SHEClosed.Actual.Limit Slab SHEUnified.TriHeat Unified.Local16
open Unified.Local17.Physical
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {γ : ℝ} {μ ν : FiniteMeasure ℝ} {u : Paths.Field Ω} {Z : Paths.Process Ω}
    {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]
    {φ : ℕ → ℕ}

theorem white_from_lower {W : WhiteNoise P F}
    (s : Gaussian.WeakSolution W γ μ Z u) (ν : FiniteMeasure ℝ) :
    Nonempty (Coupling.{w} none γ μ ν) := by
  obtain ⟨Q,hQ,A,B,C,Y,_,_,_,_,_,out⟩ := white_extend_actual s ν
  exact ⟨{Ω := Sample Q, P := prob Q, F := history Q (productF P F),
          U := Inclusion.process (lowerSide P Q) Z, V := Y,
          u := Inclusion.field (lowerSide P Q) u, v := difference Q,
          actual := ⟨A,B,C,out⟩}⟩

theorem marked_from_lower {a : Stable.Index} {D : MarkedPRM a P F}
    (s : Stable.LocalWeakSolution D γ μ Z u) (ν : FiniteMeasure ℝ) :
    Nonempty (Coupling.{w} (some a) γ μ ν) := by
  obtain ⟨Q,hQ,A,B,C,Y,_,_,_,_,_,out⟩ := marked_extend_actual s ν
  exact ⟨{Ω := Sample Q, P := prob Q, F := history Q (productF P F),
          U := Inclusion.process (lowerSide P Q) Z, V := Y,
          u := Inclusion.field (lowerSide P Q) u, v := difference Q,
          actual := ⟨A,B,C,out⟩}⟩

theorem white_full_actual (h : 1/(2:ℝ) ≤ γ ∧ γ < 1) : FullCouplings.{0} none γ := by
  intro μ ν
  obtain ⟨Λ,l,R,hR,H,hc,hr,W,X,v,hx,_⟩ := Series.gaussian_ordered_power
    (fun _ : Unit => μ) h.1 h.2
  exact white_from_lower (hx ()).1 ν

theorem marked_full_actual (a : Stable.Index) (h : 1/a.val ≤ γ ∧ γ < 1) :
    FullCouplings.{0} (some a) γ := by
  intro μ ν
  obtain ⟨Λ,l,R,hR,H,hc,hr,D,X,v,hx,_⟩ := Series.stable_ordered_power
    (fun _ : Unit => μ) a h.1 h.2
  exact marked_from_lower (hx ()).1 ν

/-- The full exponent range, including the critical endpoint on both branches. -/
theorem ordered_survival_coupling (i : Option Stable.Index)
    (h : 1/(orderedAlpha i) ≤ γ ∧ γ < 1) :
    FullCouplings.{0} i γ := by
  cases i with
  | none => exact white_full_actual h
  | some a => exact marked_full_actual a h

def ordered_survival_family (i : Option Stable.Index)
    (h : 1/(orderedAlpha i) ≤ γ ∧ γ < 1) : OrderedWeakFamily.{0} i γ :=
  family (ordered_survival_coupling i h)

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.white_from_lower
#print axioms SHEUnified.Group19.Triangle.white_from_lower
#check @SHEUnified.Group19.Triangle.marked_from_lower
#print axioms SHEUnified.Group19.Triangle.marked_from_lower
#check @SHEUnified.Group19.Triangle.white_full_actual
#print axioms SHEUnified.Group19.Triangle.white_full_actual
#check @SHEUnified.Group19.Triangle.marked_full_actual
#print axioms SHEUnified.Group19.Triangle.marked_full_actual
#check @SHEUnified.Group19.Triangle.ordered_survival_coupling
#print axioms SHEUnified.Group19.Triangle.ordered_survival_coupling
#check @SHEUnified.Group19.Triangle.ordered_survival_family
#print axioms SHEUnified.Group19.Triangle.ordered_survival_family

