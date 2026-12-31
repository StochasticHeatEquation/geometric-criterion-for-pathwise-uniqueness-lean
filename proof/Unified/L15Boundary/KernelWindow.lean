import Actual.OrderedExistence
import Unified.Local17.OrderedWeakKernel
import Unified.DotTakeover.Survival.G19DifferenceOriginal

/-! The accepted ordinary-power branch of difference survival bounds
the actual transition from every nonzero increment, for any size.
No two-solution driver construction is used here. -/

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local17.Physical
open SHEClosed.Actual.Tight.Series
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.BoundaryFive
universe v
local notation "FM" => FiniteMeasure ℝ

variable {i : Option Stable.Index} {α γ b t L : ℝ}
    {K : Unified.Local17.Physical.Law} {ν δ : FM}

def covered (L : ℝ) : Set FM :=
  {ξ | 0 < ξ.toMeasure (Icc (-L) L)}

theorem covered_meas (L : ℝ) : MeasurableSet (covered L) :=
  measurableSet_lt measurable_const ((Measure.measurable_coe measurableSet_Icc).comp
    (measurable_subtypeVal : Measurable (fun ξ : FM => ξ.toMeasure)))

theorem observed_power (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (δ : FM) (nd : δ ≠ 0) (u : ℝ≥0) :
    ∃ (S : Type) (m : MeasurableSpace S) (P : Measure S) (_ : IsProbabilityMeasure P)
      (F : Filtration ℝ≥0 m) (_ : F.IsComplete P) (_ : F.IsRightContinuous)
      (Z : Paths.Process S),
      Group19.GivenPower P F δ Z (orderedAlpha i) γ ∧ Measurable (Z u) ∧
        P.map (Z u) = orderedKernel.{0} i hg u δ := by
  cases i with
  | none =>
    obtain ⟨S,m,P,pr,F,fc,fr,W,X,x,path,_⟩ :=
      gaussian_ordered_power (fun _ : Unit => δ) hg.1 hg.2
    have weak : orderedWeak none γ P F δ (X ()) := ⟨W,x (),(path ()).1⟩
    exact ⟨S,m,P,pr,F,fc,fr,X (),Or.inl ⟨rfl,W,x (),(path ()).1⟩,
      ordered_weak_law (i := none) hg nd weak u⟩
  | some a =>
    obtain ⟨S,m,P,pr,F,fc,fr,D,X,x,path,_⟩ :=
      stable_ordered_power (fun _ : Unit => δ) a hg.1 hg.2
    have weak : orderedWeak (some a) γ P F δ (X ()) := ⟨D,x (),(path ()).1⟩
    exact ⟨S,m,P,pr,F,fc,fr,X (),Or.inr ⟨a,rfl,D,x (),(path ()).1⟩,
      ordered_weak_law (i := some a) hg nd weak u⟩

theorem kernel_window (ha : 1 < orderedAlpha i ∧ orderedAlpha i ≤ 2)
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) (ht : t ∈ Ioc (0:ℝ) 1) (L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : FM, δ ≠ 0 →
      (orderedKernel.{0} i hg t.toNNReal δ).real (covered L) ≤ C * moment δ 4 := by
  obtain ⟨_,_,D,_,_,positive,surv⟩ := Group19.difference_survival_original.{0} ha hg
  refine ⟨D t L,positive t L,?_⟩
  intro δ nd
  obtain ⟨S,m,P,pr,F,fc,fr,Z,weak,mz,law⟩ := observed_power hg δ nd t.toNNReal
  have bound := surv (P := P) (F := F) (δ := δ) (Z := Z) (Or.inl weak)
  rw [← law,map_measureReal_apply mz (covered_meas L)]
  exact (bound.2 t ht.1 ht.2 L).2

end SHEUnified.BoundaryFive
