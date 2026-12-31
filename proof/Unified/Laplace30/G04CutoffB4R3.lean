import Unified.Laplace30.G04CutoffB3R3

/-! B1--B5, source-only. V8 lattice-cutoff-comparison with every real
positive epsilon and every representing kappa. Deterministic symbol,
physical occupation and final sign wrapper only; L34 retains the
actual forward Evolution proof. Pending Lean replay. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Theory14.Dual (Model)
open SHEUnified.R3 (Start)
open scoped NNReal ENNReal Topology Interval
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
namespace Unified.Laplace30.DualOrder.Lattice

variable {D : Finset ℤ} {ξ γ α ε l : ℝ} {κ : Measure ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ≥0} {X : Profile → ℝ → Ω → Profile}

/-- B4: integrability on the true occupation measure, exact read as
the original iterated time/product expectation, and nonnegative total.
This uses the deterministic bounded defect, not any chosen cutoff
sequence, and does not require a new comparison equation. -/
theorem arbitrary_occupation_read_R2 {L : Model D}
    (hξ : 0 < ξ) (ha' : L.α ≤ 2) (hg : 1/L.α ≤ γ) (hu : γ < 1)
    (hκ : Represents L.κ ξ L.α γ)
    (hX : Evolution P D L.l ξ γ L.α L.e T X)
    (f : Start D) (V W : Family L) (hV : Strong L V W)
    (x : Profile) (hx : x ∈ cone D) :
    let occ := arbitraryOccupation_R2 P L T (X x) f V
    Integrable (fun p => defect L ξ γ p.1 p.2) occ ∧
    (∫ p, defect L ξ γ p.1 p.2 ∂occ) =
      (∫ t in (0:ℝ)..(T:ℝ), ∫ z, defect L ξ γ (X x t z.1)
        (dualPath L f V ((T:ℝ)-t) z.2) ∂P.prod (Q L)) ∧
    0 ≤ ∫ p, defect L ξ γ p.1 p.2 ∂occ := by
  intro occ
  obtain ⟨mg,hfin,hmass,hpos⟩ := arbitrary_occupation_law_R2 hX f V W hV x hx
  let _ : IsFiniteMeasure occ := hfin
  have ha₀ := (zero_lt_one.trans L.hα).le
  have hg₀ := (div_nonneg zero_le_one ha₀).trans hg
  have rep : Theory13.DC30.Represents L.κ ξ γ L.α := fun r hr =>
    ⟨(hκ.identity r hr).1,(hκ.identity r hr).2.symm⟩
  have ma := Theory13.DC30.action_measurable D L.l L.e L.hε rep hg₀ ha₀
    (C:=Theory13.exponent ξ γ L.α) (Or.inl rfl)
  have mb := Theory13.DC30.action_measurable D L.l L.e L.hε rep hg₀ ha₀
    (C:=Theory13.truncated L.κ L.ε) (Or.inr rfl)
  have md : Measurable (fun p : Profile × Profile => defect L ξ γ p.1 p.2) := by
    unfold defect
    simp_rw [← Theory13.action_sub]
    exact ma.sub mb
  have hi : Integrable (fun p => defect L ξ γ p.1 p.2) occ := by
    refine Integrable.of_bound md.aestronglyMeasurable (Theory13.DC30.budget D L.l ξ γ L.α) ?_
    filter_upwards [hpos] with p hp
    have hb := arbitrary_defect_budget_R2 hξ ha' hg hu hκ hp.1 hp.2
    rw [Real.norm_of_nonneg hb.1]
    exact hb.2
  refine ⟨hi,?_,?_⟩
  · rw [intervalIntegral.integral_of_le T.coe_nonneg]
    unfold occ arbitraryOccupation_R2
    rw [integral_map mg.aemeasurable md.aestronglyMeasurable]
    exact integral_prod _ (hi.comp_measurable mg)
  · exact integral_nonneg_of_ae (hpos.mono fun p hp =>
      (arbitrary_defect_budget_R2 hξ ha' hg hu hκ hp.1 hp.2).1)

end Unified.Laplace30.DualOrder.Lattice
#print axioms Unified.Laplace30.DualOrder.Lattice.arbitrary_occupation_read_R2
