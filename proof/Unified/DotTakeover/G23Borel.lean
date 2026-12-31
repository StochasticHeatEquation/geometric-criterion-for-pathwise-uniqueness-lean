import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Defs

noncomputable section
namespace G23.BorelLaws
open MeasureTheory ProbabilityTheory Set
variable {Λ Z X : Type*} [MeasurableSpace Λ] [MeasurableSpace Z] [MeasurableSpace X]
  [MeasurableSpace.CountablySeparated Λ] [StandardBorelSpace Z]

/-- Countable tests for a *witness*, which need not be uniquely determined
    by the law. No measurable choice of solutions is used. -/
theorem fixed_coefficient_borel_laws
    (Q : Λ → Measure X) [∀ a, IsProbabilityMeasure (Q a)] (solution : Λ → Measure X → Prop)
    (unique : ∀ a ν, solution a ν → ν = Q a)
    (start : Z → Λ) (hstart : Measurable start)
    (test : ℕ → Set Z) (htest : ∀ i, MeasurableSet (test i))
    (readout : Z → Measure X) (hread : Measurable readout)
    (sound : ∀ z, (∀ i, z ∈ test i) → solution (start z) (readout z))
    (full : ∀ a, ∃ z, start z = a ∧ ∀ i, z ∈ test i) :
    Measurable (fun a => Q a) ∧
      ∃ K : Kernel Λ X, IsMarkovKernel K ∧ ∀ a, K a = Q a := by
  let W := ⋂ i, test i
  have hw : MeasurableSet W := MeasurableSet.iInter htest
  letI : StandardBorelSpace W := hw.standardBorel
  let π : W → Λ := fun z => start z.val
  have hm : Measurable π := hstart.comp measurable_subtypeVal
  have surj : Function.Surjective π := by
    intro a
    obtain ⟨z,rfl,hz⟩ := full a
    exact ⟨⟨z,mem_iInter.mpr hz⟩,rfl⟩
  have lift : (fun a => Q a) ∘ π = readout ∘ (Subtype.val : W → Z) := by
    funext z
    exact (unique _ _ (sound z.val (mem_iInter.mp z.property))).symm
  have borel : Measurable (fun a => Q a) := by
    apply (hm.measurable_comp_iff_of_surjective surj).mp
    rw [lift]
    exact hread.comp measurable_subtypeVal
  let K : Kernel Λ X := ⟨fun a => Q a,borel⟩
  exact ⟨borel,K,⟨fun a => inferInstanceAs (IsProbabilityMeasure (Q a))⟩,fun _ => rfl⟩

omit [StandardBorelSpace Z] in
/-- The fixed random seed can encode additional randomness besides the driver.
The output sigma algebra may be generated just by time evaluations and array
coordinates. No Polish topology on the path space enters the descent. -/
theorem readout_measurable {U : Type*} [MeasurableSpace U] (ν : Measure U)
    [IsProbabilityMeasure ν] (read : Z × U → X) (h : Measurable read) :
    Measurable (fun z : Z => ν.map (fun u => read (z,u))) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  have e : (fun z : Z => ν.map (fun u => read (z,u)) B) =
      (fun z => ν (Prod.mk z ⁻¹' (read ⁻¹' B))) := by
    funext z
    exact Measure.map_apply (h.comp measurable_prodMk_left) hB
  rw [e]
  exact measurable_measure_prodMk_left (h hB)

theorem seeded_kernel {U : Type*} [MeasurableSpace U] (ν : Measure U)
    [IsProbabilityMeasure ν] (read : Z × U → X) (h : Measurable read)
    (Q : Λ → Measure X) [∀ a, IsProbabilityMeasure (Q a)] (solution : Λ → Measure X → Prop)
    (unique : ∀ a law, solution a law → law = Q a)
    (start : Z → Λ) (hstart : Measurable start)
    (test : ℕ → Set Z) (htest : ∀ i, MeasurableSet (test i))
    (sound : ∀ z, (∀ i, z ∈ test i) →
      solution (start z) (ν.map (fun u => read (z,u))))
    (full : ∀ a, ∃ z, start z = a ∧ ∀ i, z ∈ test i) :
    ∃ K : Kernel Λ X, IsMarkovKernel K ∧ ∀ a, K a = Q a :=
  (fixed_coefficient_borel_laws Q solution unique start hstart test htest _
    (readout_measurable ν read h) sound full).2

#print axioms fixed_coefficient_borel_laws
#print axioms readout_measurable
#print axioms seeded_kernel
end G23.BorelLaws
