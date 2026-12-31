import Unified.BridgeCompensated
import Unified.BridgeField
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {g : Ω × Point → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]

open Unified.Gaussian Unified.Clock
variable {D : MarkedPRM a P F} {γ : ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω}

/-- Original tested local equation with the local square and variation parts
of the compensated random measure. No convergence or clock assumption. -/
def LocalIdentity (D : MarkedPRM a P F) (γ : ℝ) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) (f : ℝ → ℝ) : Prop :=
  Integrable f (μ : Measure ℝ) ∧
  ∃ I, Compensated D (fun z => markField γ u f z.1 z.2) I ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    Integrable f (X t ω : Measure ℝ) ∧
    Integrable (deriv (deriv f)) (X t ω : Measure ℝ) ∧
    IntegrableOn (drift X f ω) (Ioc 0 (t : ℝ)) volume ∧
    pair (X t ω) f = pair μ f + (1/2 : ℝ) * (∫ s in Ioc (0 : ℝ) (t : ℝ), drift X f ω s)
      + I t ω

structure LocalSolution (D : MarkedPRM a P F) (γ : ℝ) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  admissible : 1 / a.val ≤ γ ∧ γ < 1
  nonzero : μ ≠ 0
  paths : Paths.PathData P F a.val μ X u
  equation : ∀ f, IsTest f → LocalIdentity D γ μ X u f

variable [F.IsComplete P] [F.IsRightContinuous]

theorem LocalSolution.toSolution (h : LocalSolution D γ μ X u) : Solution D γ μ X u := by
  refine ⟨h.admissible,h.nonzero,h.paths,fun f hf => ?_⟩
  obtain ⟨hm,I,hi,he⟩ := h.equation f hf
  exact ⟨hm,I,hi.isIntegral,he⟩

theorem LocalSolution.global_clock (h : LocalSolution D γ μ X u) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, power u (a.val*γ) ω p ∂spaceTime T) < ∞ :=
  h.toSolution.global_clock

/-- The clock is used only in the reverse translation. -/
theorem Solution.toLocal (h : Solution D γ μ X u) : LocalSolution D γ μ X u := by
  refine ⟨h.admissible,h.nonzero,h.paths,fun f hf => ?_⟩
  obtain ⟨hm,I,hi,he⟩ := h.equation f hf
  have hp := markField_predictable h.paths.predictable γ hf.1.continuous.measurable
  exact ⟨hm,I,IsIntegral.compensated hi hp (h.localCost hf),he⟩

theorem localSolution_iff : LocalSolution D γ μ X u ↔ Solution D γ μ X u :=
  ⟨LocalSolution.toSolution,Solution.toLocal⟩

theorem LocalSolution.test_version (h : LocalSolution D γ μ X u) {f : ℝ → ℝ}
    (hf : IsTest f) :
    ∃ I : ℝ≥0 → Ω → ℝ, Compensated D (fun z => markField γ u f z.1 z.2) I ∧
      Adapted F I ∧ Measurable (Function.uncurry I) ∧ (∀ ω, IsCadlag (fun t => I t ω)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        IntegrableOn (drift X f ω) (Ioc 0 (t : ℝ)) volume ∧
        pair (X t ω) f = pair μ f + (1/2 : ℝ) * (∫ s in Ioc (0 : ℝ) (t : ℝ), drift X f ω s)
          + I t ω := by
  obtain ⟨_,I,hi,he⟩ := h.equation f hf
  obtain ⟨J,hj,ha,hm,hc⟩ := (D.exists_compensated_iff hi.predictable).mpr hi.localCost
  refine ⟨J,hj,ha,hm,hc,?_⟩
  filter_upwards [he,hi.unique hj] with ω hw hω t
  rw [← hω t]
  exact (hw t).2.2

theorem LocalSolution.increments (h : LocalSolution D γ μ X u) (f : ℝ → ℝ) (hf : IsTest f) :
    ∃ I, Compensated D (fun z => markField γ u f z.1 z.2) I ∧ ∀ᵐ ω ∂P, ∀ a t : ℝ≥0, a ≤ t →
      IntegrableOn (drift X f ω) (Ioc (a : ℝ) (t : ℝ)) volume ∧
      pair (X t ω) f = pair (X a ω) f +
        (1/2 : ℝ) * (∫ s in Ioc (a : ℝ) (t : ℝ), drift X f ω s) +
        (I t ω - I a ω) := by
  obtain ⟨_, I, hi, he⟩ := h.equation f hf
  refine ⟨I, hi, ?_⟩
  filter_upwards [he] with ω hw
  intro a t hat
  obtain ⟨_, _, ha, ea⟩ := hw a
  obtain ⟨_, _, ht, et⟩ := hw t
  have hsub := ht.mono_set (Ioc_subset_Ioc_left (show 0 ≤ (a : ℝ) from a.val_nonneg))
  refine ⟨hsub, ?_⟩
  have hu : Ioc (0 : ℝ) a ∪ Ioc (a : ℝ) t = Ioc 0 (t : ℝ) := by
    ext s
    have ha0 : 0 ≤ (a : ℝ) := a.val_nonneg
    have hat' : (a : ℝ) ≤ (t : ℝ) := hat
    simp only [mem_union, mem_Ioc]
    grind
  have hi := setIntegral_union (s := Ioc (0 : ℝ) a) (t := Ioc (a : ℝ) t)
    (disjoint_left.mpr (fun _ hx hy => not_lt_of_ge hx.2 hy.1))
    measurableSet_Ioc ha hsub
  rw [hu] at hi
  rw [et, ea, hi]
  ring

end Unified.Stable
