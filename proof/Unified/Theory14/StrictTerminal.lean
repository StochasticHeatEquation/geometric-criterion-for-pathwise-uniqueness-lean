import Unified.Theory14.StrictVisits
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Order.Cadlag
import Mathlib.Probability.Process.Adapted

noncomputable section
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
namespace Unified.Theory14.StrictVisits

variable {Ω : Type*} [m : MeasurableSpace Ω]
variable {P : Measure Ω} {F : Filtration ℕ m}

variable {E : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E]

/-- Restrict to the convergence set, then use the definition of the
subspace sigma algebra. The convergence set need not be past measurable. -/
theorem on_subset {S : Set Ω} {f : ℕ → Ω → E} {g : Ω → E}
    (hf : ∀ n, Measurable (f n))
    (ht : ∀ ω ∈ S, Tendsto (fun n => f n ω) atTop (𝓝 (g ω)))
    {U : Set E} (hu : MeasurableSet U) :
    ∃ C : Set Ω, MeasurableSet C ∧ ∀ ω ∈ S, g ω ∈ U ↔ ω ∈ C := by
  have hm : Measurable (fun w : S => g w.val) :=
    measurable_of_tendsto_metrizable (f := fun n (w : S) => f n w.val)
      (fun n => (hf n).comp measurable_subtypeVal)
      (tendsto_pi_nhds.mpr fun w => ht w.val w.property)
  obtain ⟨C,hC,he⟩ := hm hu
  exact ⟨C,hC,fun ω hω => (Set.ext_iff.mp he ⟨ω,hω⟩).symm⟩

theorem past_of_limit {f : ℕ → Ω → E} {g : Ω → E}
    (hf : ∀ n, Measurable[F n] (f n))
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω)))
    {U : Set E} (hu : MeasurableSet U) : PastVersion P F (g ⁻¹' U) := by
  let S := {ω | Tendsto (fun n => f n ω) atTop (𝓝 (g ω))}
  obtain ⟨C,hC,h⟩ := on_subset (m := ⨆ n, F n) (S := S) (g := g) (f := f)
    (fun n => (hf n).mono (le_iSup (fun n => F n) n) le_rfl) (fun _ hw => hw) hu
  exact ⟨C,hC,ht.mono fun ω hw => h ω hw⟩

variable {X : ℝ≥0 → Ω → E} {t : ℕ → ℝ≥0}

theorem terminal_version (hm : ∀ i, Measurable[F i] (X (t i)))
    (ht : Tendsto t atTop (𝓝[<] (1 : ℝ≥0)))
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun s => X s ω))
    (he : ∀ᵐ ω ∂P, X 1 ω = Function.leftLim (fun s => X s ω) 1)
    {U : Set E} (hu : MeasurableSet U) : PastVersion P F (X 1 ⁻¹' U) := by
  refine past_of_limit hm ?_ hu
  filter_upwards [hc,he] with ω hw eq
  rw [eq]
  exact (hw.tendsto_nhdsLT_leftLim _).comp ht

end Unified.Theory14.StrictVisits
