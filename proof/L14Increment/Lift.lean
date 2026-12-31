import L14Increment.TimeCut
import Actual.LiftDriver
import Actual.MatchLimit
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type} {H : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

open Tight Local17.Physical PathSpace
variable {i : Option Stable.Index} {δ : FiniteMeasure ℝ}
    {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}

set_option synthInstance.maxSize 1200

namespace Marked
open Unified.Couple
variable {Y : Ω → Source a} {C : Ω → Counts}

variable [P.IsComplete] {Z : Ω → Full} (hz : Measurable Z)
  (hy : MeasurePreserving Y P (sourceLaw a))
  (hc : C =ᵐ[P] counts (madeDriver a) ∘ Y)
  (visible : ∀ t, Measurable[info a Z t] (firstCounts a t ∘ C))
  (free : ∀ t, Indep (usual P (history a hz) t) (aug P (delayed a C t)) P)

include hy hc visible free in
theorem lift :
    ∃ B : MarkedPRM a P (usual P (history a hz)), B.N = (madeDriver a).N ∘ Y := by
  let D := madeDriver a
  have hp (t : ℝ≥0) (A : Window a) (ha : ∀ z ∈ A.carrier, z.1 ≤ t) :
      Measurable[usual P (history a hz) t] (D.count A ∘ Y) := by
    apply Measurable.of_comap_le
    unfold usual
    rw [Filtration.rightCont_eq]
    exact le_iInf fun u => le_iInf fun h => (past_cut hy hc h (visible u) A ha).comap_le
  have hi (t : ℝ≥0) : Indep (usual P (history a hz) t)
      (futureCounts (fun A => D.count A ∘ Y) t) P :=
    indep_of_indep_of_le (free t) le_rfl (windows hy hc t)
  refine ⟨{
    N := D.N ∘ Y
    eval B hb := (D.eval B hb).comp hy.measurable
    count A := D.count A ∘ Y
    measurable A := (D.measurable A).comp hy.measurable
    version A := hy.quasiMeasurePreserving.ae (D.version A)
    law A := by rw [← Measure.map_map (D.measurable A) hy.measurable,hy.map_eq,D.law]
    disjoint := lift_disjoint D hy
    past := hp
    future := hi }, rfl⟩

include hy visible free in
theorem original_driver {S : Ω → Tight.State}
    (align : ∀ᵐ z ∂P, (C z,(S z).2) =
      (counts (madeDriver a) (Y z),Limit.stable (madeDriver a) (Y z))) :
    HasDriver (some a) P (usual P (history a hz)) S := by
  have e : C =ᵐ[P] counts (madeDriver a) ∘ Y :=
    align.mono fun z he => congrArg Prod.fst he
  obtain ⟨B,hB⟩ := lift hz hy e visible free
  have h := stable_pull (madeDriver a) B hy hB
    (j:=fun n => n+2) (fun n => by omega) (prog strictMono_id)
  refine ⟨B,?_⟩
  filter_upwards [align,h] with z h₁ h₂
  exact (congrArg Prod.snd h₁).trans h₂.symm

end Marked

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Marked.lift
#print axioms SHEUnified.L14Increment.Marked.original_driver
