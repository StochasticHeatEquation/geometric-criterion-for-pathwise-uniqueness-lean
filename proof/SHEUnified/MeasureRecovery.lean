import SHEUnified.MassSimplicity
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

open MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal

namespace SHEUnified
variable {E M Ω : Type} [MeasurableSpace E] [MeasurableSpace M] [StandardBorelSpace M]
    [MeasurableSpace Ω] {P : Measure Ω}

/-- Upgrade equality of each fixed evaluation to equality of the
random measures on a single event of full probability. We only take
countably many intersections of full-measure events, even though the
output is equality on all Borel sets. -/
theorem poisson_evaluations_determine [CountablyGenerated E] {μ : Measure E} [SigmaFinite μ]
    {N D : Ω → Measure E} (law : PoissonLaw P μ N)
    (same : ∀ B, MeasurableSet B → μ B ≠ ∞ → ∀ᵐ ω ∂P, N ω B = D ω B) :
    N =ᵐ[P] D := by
  let C := generateSetAlgebra (countableGeneratingSet E)
  have cc : C.Countable := countable_generateSetAlgebra countable_countableGeneratingSet
  have gen : ‹MeasurableSpace E› = generateFrom C := by
    unfold C
    rw [generateFrom_generateSetAlgebra_eq,generateFrom_countableGeneratingSet]
  have pi : IsPiSystem C := fun _ hs _ ht _ =>
    isSetAlgebra_generateSetAlgebra.inter_mem hs ht
  have base (B : Set E) (hb : B ∈ C) : MeasurableSet B := by
    exact (show generateFrom C ≤ ‹MeasurableSpace E› from gen.ge) B (measurableSet_generateFrom hb)
  have win (n : ℕ) :
      ∀ᵐ ω ∂P, N ω (spanningSets μ n) ≠ ∞ ∧ N ω (spanningSets μ n) = D ω (spanningSets μ n) ∧
        ∀ B ∈ C, N ω (B ∩ spanningSets μ n) = D ω (B ∩ spanningSets μ n) := by
    have m := measurableSet_spanningSets μ n
    have f := (measure_spanningSets_lt_top μ n).ne
    have tests : ∀ᵐ ω ∂P, ∀ B ∈ C, N ω (B ∩ spanningSets μ n) = D ω (B ∩ spanningSets μ n) :=
      (ae_ball_iff cc).mpr (fun B hb => same _ ((base B hb).inter m)
        (ne_top_of_le_ne_top f (measure_mono inter_subset_right)))
    filter_upwards [(poisson_mass_count law m f).2.1,same _ m f,tests] with ω hw he ht
    exact ⟨by rw [hw]; exact ENNReal.natCast_ne_top _,he,ht⟩
  filter_upwards [ae_all_iff.mpr win] with ω hw
  refine Measure.ext_of_generateFrom_of_cover gen (countable_range (spanningSets μ)) pi
    (by rw [sUnion_range,iUnion_spanningSets]) ?_ ?_ ?_
  · rintro _ ⟨n,rfl⟩
    exact (hw n).1
  · rintro _ ⟨n,rfl⟩
    exact (hw n).2.2
  · rintro _ ⟨n,rfl⟩
    exact (hw n).2.1

/-- The given random measure itself is the counting measure of its
actual singleton support, simultaneously on the full measurable space. -/
theorem poisson_measure_is_counting [IsProbabilityMeasure P]
    {η : Measure M} [SigmaFinite η] {v : ℝ} {N : Ω → Measure (ℝ × M)}
    (law : PoissonLaw P ((volume.restrict (Ioc 0 v)).prod η) N) :
    N =ᵐ[P] fun ω => Measure.count.restrict (massPoints N ω) := by
  apply poisson_evaluations_determine law
  intro B mb fb
  filter_upwards [(poisson_mass_count law mb fb).2.1,
    poisson_mass_support law (poisson_mass_simple law) mb fb] with ω hm hs
  rw [Measure.restrict_apply mb,hm,hs]

end SHEUnified
