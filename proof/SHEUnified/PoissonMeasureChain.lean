import SHEUnified.GeneralPoissonChain
import SHEUnified.MassSimplicity

open MeasureTheory ProbabilityTheory Filter Set Unified.Theory14
open scoped ENNReal NNReal

namespace SHEUnified

variable {M Ω : Type} [MeasurableSpace M] [StandardBorelSpace M] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : Measure M} [SigmaFinite η]
    {d : ℕ} {v l : ℝ} {N : Ω → Measure (ℝ × M)}

/-- Restricting the driving measure to the observation horizon leaves
the actual accepted points and the whole given interlacing intact.
No assertions about the post-state after v are used. -/
theorem restrict_mass_chain {S : Scheme d (ℝ × M)} {f : State d}
    {F : ℝ → ℝ → State d →o State d} {V U : ℝ → State d}
    {ω : Ω} (he : Interlaces S f v Prod.fst F (massPoints N ω) V U) :
    let A := massPoints (fun a => (N a).restrict (Ioc 0 v ×ˢ univ)) ω
    Interlaces S f v Prod.fst F A V U ∧
      acceptedSet S v Prod.fst A U = acceptedSet S v Prod.fst (massPoints N ω) U := by
  apply retain_accepted he
  · intro p hp hzero
    exact hp (le_antisymm ((Measure.restrict_apply_le _ _).trans hzero.le) zero_le)
  · intro p hp
    have hmem : p ∈ Ioc 0 v ×ˢ (univ : Set M) := ⟨⟨hp.2.1,hp.2.2.1⟩,mem_univ _⟩
    change (N ω).restrict (Ioc 0 v ×ˢ univ) {p} ≠ 0
    rw [Measure.restrict_apply (measurableSet_singleton _),singleton_inter_of_mem hmem]
    exact hp.1

/-- A random measure on any time domain containing (0,v] is enough.
All raw atom bounds, the point-count version and the configuration-space
approximations are consequences of its law. -/
theorem poisson_measure_chain_correlation (hv : 0 < v) (hl : 0 < l)
    {D : Set ℝ} (dom : Ioc 0 v ⊆ D)
    (law : PoissonLaw P ((volume.restrict D).prod η) N)
    (S : Scheme d (ℝ × M)) (f : State d) (F : ℝ → ℝ → State d →o State d)
    (flow : FlowOn v F) (hcalc : MeasurableConstruction S f F v)
    (V U : Ω → ℝ → State d)
    (he : ∀ᵐ ω ∂P, Interlaces S f v Prod.fst F (massPoints N ω) (V ω) (U ω))
    (hf : ∀ᵐ ω ∂P, (acceptedSet S v Prod.fst (massPoints N ω) (U ω)).Finite)
    (x y : State d) :
    0 ≤ covariance (fun ω => test l x (V ω v)) (fun ω => test l y (V ω v)) P := by
  let W := Ioc 0 v ×ˢ (univ : Set M)
  have mw : MeasurableSet W := measurableSet_Ioc.prod MeasurableSet.univ
  have sublaw := poisson_law_restrict law mw
  have eq : ((volume.restrict D).prod η).restrict W =
      (volume.restrict (Ioc 0 v)).prod η := by
    unfold W
    rw [← Measure.prod_restrict,Measure.restrict_univ,Measure.restrict_restrict_of_subset dom]
  rw [eq] at sublaw
  obtain ⟨I⟩ := timed_poisson_input sublaw
  refine general_poisson_chain_correlation hv hl I S f F flow hcalc V U ?_ ?_ x y
  · filter_upwards [he] with ω h using (restrict_mass_chain h).1
  · filter_upwards [he,hf] with ω h hg
    exact (restrict_mass_chain h).2.symm ▸ hg

/-- The positive-time Poisson measure in the chain correlation theorem.
This conclusion is written directly in terms of the two exponentials. -/
theorem positive_poisson_chain_correlation (hv : 0 < v) (hl : 0 < l)
    (law : PoissonLaw P ((volume.restrict (Ioi (0 : ℝ))).prod η) N)
    (S : Scheme d (ℝ × M)) (f : State d) (F : ℝ → ℝ → State d →o State d)
    (flow : FlowOn v F) (hcalc : MeasurableConstruction S f F v)
    (V U : Ω → ℝ → State d)
    (he : ∀ᵐ ω ∂P, Interlaces S f v Prod.fst F {p | N ω {p} ≠ 0} (V ω) (U ω))
    (hf : ∀ᵐ ω ∂P, (acceptedSet S v Prod.fst {p | N ω {p} ≠ 0} (U ω)).Finite)
    (x y : State d) :
    0 ≤ covariance (fun ω => Real.exp (-l * ∑ i, (x i : ℝ) * (V ω v i : ℝ)))
      (fun ω => Real.exp (-l * ∑ i, (y i : ℝ) * (V ω v i : ℝ))) P := by
  exact poisson_measure_chain_correlation hv hl (fun _ hp => hp.1) law S f F flow hcalc V U he hf x y

end SHEUnified
