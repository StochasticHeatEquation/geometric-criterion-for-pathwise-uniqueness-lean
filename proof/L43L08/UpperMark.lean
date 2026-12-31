import L43L08.EditAtom
import Unified.Local16.UniformClockRootPaths
import L43L08.Paths

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local16.ClockRoot (WhiteEquation MarkedEquation)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open Unified.Local16.Strong (Fixed)
open SHEClosed.Actual (amplitude amplitude_pred)
open Unified.Theory10 Unified.Couple.Lip SHEUnified.R2
open scoped NNReal ENNReal Unified.Conv
namespace DotCM.Order43
set_option maxHeartbeats 2500000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u v : Paths.Field Ω}
    {T : ℝ≥0} {A : Set Ω}

open Unified.Stable
variable {a : Index} {D : MarkedPRM a P F} {b : Fixed a.val} {h : ℝ≥0} {c : ℝ}

/-- An explicitly physical jump. No stopping-time proof, source table,
comparison, density sign or moment assertion is bundled into this formula. -/
def oneHeat (D : MarkedPRM a P F) (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (v : Paths.Field Ω) (ω : Ω) (p : ℝ × ℝ) :=
  let τ := lowTime D s hh x hc ω
  if τ < (p.1.toNNReal : WithTop ℝ≥0) then
    insertedKernel none τ
      (pointMass (DotCM.Gate.sample D s hh x hc (impulse a h c v) 0 ω)
        (DotCM.Gate.sample D s hh x hc (fun z => z.2.2.1) 0 ω)) p
  else 0

theorem oneHeat_eq (D : MarkedPRM a P F) (T s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (pv : Paths.PredictableField F.predictable v) :
    addedHeat D T s hh x hc pv = oneHeat D s hh x hc v := by
  funext ω p
  simp [addedHeat,givenField,beforeInput,editTable,startKernel,oneHeat]
  rfl

/-- The remaining identity for the edited upper reader on the original PRM.
At the edited point the coefficient is the predictable *upper* field. -/
def UpperMark (D : MarkedPRM a P F) (b : Fixed a.val) (γ : ℝ) (μ : FiniteMeasure ℝ)
    (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) (v : Paths.Field Ω) (T : ℝ≥0) : Prop :=
  ∃ M, Tail.Jump Conv.basis D (Conv.integrand T 1 (amplitude b.scheme γ v)) 0 T univ M ∧
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, (v p.1.toNNReal ω p.2 : ℝ) =
      HeatStart.evolve μ p.1 p.2 +
        oneHeat D s hh x hc (amplitude b.scheme γ v) ω p + M T ω p

theorem mark_order (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (sol : MarkedPath D b.scheme γ μ X u) (hg : 0 ≤ γ) (hl : γ ≤ 1)
    (pv : Paths.PredictableField F.predictable v)
    (up : UpperMark D b γ μ s hh x hc v T) :
    (∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, u p.1.toNNReal ω p.2 ≤ v p.1.toNNReal ω p.2) ∧
    (∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → p.1 ∈ Ioc 0 T → u p.1 ω p.2.1 ≤ v p.1 ω p.2.1) := by
  have q : MarkedEquation D b.scheme γ μ X u := ⟨sol.data,sol.equation⟩
  obtain ⟨N,ju,eu⟩ := Conv.RootPath.marked_mild q T
  obtain ⟨M,jv,ev⟩ := up
  have pc := amplitude_pred b.scheme γ pv
  rw [← oneHeat_eq D T s hh x hc pc] at ev
  exact marked_pair D b (editTable D s hh x hc pc) hg hl sol.data.predictable pv ju jv
    (fun _ p => HeatStart.evolve μ p.1 p.2) (eu.mono fun _ k => k.2.2.2) ev

theorem mark_strips (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (sol : MarkedPath D b.scheme γ μ X u) (hg : 0 ≤ γ) (hl : γ ≤ 1)
    (pv : Paths.PredictableField F.predictable v)
    (up : ∀ n : ℕ, UpperMark D b γ μ s hh x hc v n) :
    Strips P A u v := fun n =>
  (mark_order s hh x hc sol hg hl pv (up n)).1.mono fun _ hw _ => hw

end DotCM.Order43
