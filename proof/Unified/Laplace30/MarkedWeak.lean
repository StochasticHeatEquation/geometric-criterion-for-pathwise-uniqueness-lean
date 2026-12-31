import Unified.Laplace30.ActualWeak
open MeasureTheory Filter Set SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30
universe u
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {K : Terminal} {Y : DualOrder.GridFamily Ω}
    {U : State → Paths.Process Ω} {d : ClockRoot.Driver P F α} {B : Strong.Fixed α}

open Theory12.DC30 (Strip CutRead)

def MarkedReads {a : Stable.Index} (D : Stable.MarkedPRM a P F)
    (T : ℝ≥0) (Y : DualOrder.GridFamily Ω) (U : State → Paths.Process Ω) : Prop :=
  ∀ μ : State, ∃ S : Strip, ∀ k,
    Nonempty (CutRead D S μ.toMeasure T (DualOrder.gridAt Y T μ) (U μ T) k)

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem marked_pass {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    (ht : 0 < T) (r : MarkedReads D T Y U)
    (hy : ∀ k, ∀ x ∈ DualOrder.Lattice.cone (DualOrder.domain k),
      Theory13.DC30.Law P (DualOrder.domain k) T (Y k x)) :
    DualOrder.GridPass P U T Y := by
  refine ⟨fun k x hx => (hy k x hx).positive,?_,?_⟩
  · intro μ k
    exact measurable_pi_iff.mpr fun i => (measurable_pi_apply i.val).comp
      ((hy k _ (DualOrder.start_nonneg k μ)).obs T ⟨T.coe_nonneg,le_rfl⟩)
  · intro μ
    obtain ⟨S,hS⟩ := r μ
    exact DualOrder.marked_probes ht hS

theorem marked_weak {a : Stable.Index} {D : Stable.MarkedPRM a P F} {b : Strong.Fixed a.val}
    (hs : SchemeTerminal.{u} (ofFixed b) γ T K) (ok : RootAux.Admissible a.val γ)
    (ht : 0 < T) (u : DualOrder.Physical (.marked D) b γ U)
    (r : MarkedReads D T Y U)
    (hy : ∀ k, ∀ x ∈ DualOrder.Lattice.cone (DualOrder.domain k),
      Theory13.DC30.Law P (DualOrder.domain k) T (Y k x)) :
    Mesh.WeakPass K (Mesh.realized P Y T) :=
  hs.weak_actual ok u (marked_pass ht r hy)
    (fun k x hx => (hy k x hx).obs T ⟨T.coe_nonneg,le_rfl⟩)

/-- One coupling per parameter, regularization and horizon is enough.
All input laws, clocks and mesh indices are retained. -/
inductive ForwardData (γ : ℝ) (T : ℝ≥0) : {α : ℝ} → Strong.Fixed α → Prop where
  | white {Λ : Type u} [n : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
      {G : Filtration ℝ≥0 n} [G.IsComplete Q] [G.IsRightContinuous]
      {b : Strong.Fixed 2} (W : WhiteNoise Q G)
      (dyn : ∀ k : ℕ, DualOrder.WhiteDynkin W (k+2) b.ξ γ T) :
      ForwardData γ T b
  | marked {Λ : Type u} [n : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
      {G : Filtration ℝ≥0 n} [G.IsComplete Q] [G.IsRightContinuous]
      {a : Stable.Index} {b : Strong.Fixed a.val} {D : Stable.MarkedPRM a Q G}
      {V : State → Paths.Process Λ} {Z : DualOrder.GridFamily Λ}
      (u : DualOrder.Physical (.marked D) b γ V)
      (e : DualOrder.GridEvolution Q b γ T Z)
      (r : MarkedReads D T Z V) :
      ForwardData γ T b

end Unified.Laplace30
