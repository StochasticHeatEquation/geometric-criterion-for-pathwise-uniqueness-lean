import Unified.MildBase
import Unified.ClockCutoff
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Mild
open Unified.Gaussian
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {T : ℝ≥0} {X : Paths.Process Ω}

theorem good_block (s t : ℝ≥0) {f : ℝ → ℝ} (hf : IsTest f) : Good (block s t f) := by
  obtain ⟨B,hB⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  refine ⟨?_,B,fun z => ?_⟩
  · have he : block s t f = (Prod.fst ⁻¹' Ioc s t).indicator (fun z => f z.2) := by
      ext z
      by_cases hz : z.1 ∈ Ioc s t <;> simp [block,hz]
    rw [he]
    exact (hf.1.continuous.measurable.comp measurable_snd).indicator (measurable_fst measurableSet_Ioc)
  · by_cases hz : z.1 ∈ Ioc s t
    · simpa [block,hz] using hB z.2
    · simpa [block,hz] using (norm_nonneg _).trans (hB z.2)

theorem Good.add {f g : Test} (hf : Good f) (hg : Good g) : Good (f + g) := by
  obtain ⟨h,B,hB⟩ := hf
  obtain ⟨k,C,hC⟩ := hg
  exact ⟨h.add k,B+C,fun z => (norm_add_le _ _).trans (add_le_add (hB z) (hC z))⟩

abbrev Family := ℝ → ℝ → ℝ

def strip (T : ℝ≥0) := Icc (0:ℝ) (T:ℝ) ×ˢ (univ : Set ℝ)
def spaceDeriv (φ : Family) : Family := fun t => deriv (deriv (φ t))
def onTime (T : ℝ≥0) (φ : Family) : Test :=
  fun z => (Ioc 0 T).indicator (fun s : ℝ≥0 => φ s z.2) z.1

structure Regular (T : ℝ≥0) (φ ψ : Family) (C : ℝ) : Prop where
  pos : 0 ≤ C
  test : ∀ s ∈ Icc (0:ℝ) (T:ℝ), IsTest (φ s)
  time : ∀ s ∈ Icc (0:ℝ) (T:ℝ), ∀ x, HasDerivAt (fun t => φ t x) (ψ s x) s
  lap : ContinuousOn (Function.uncurry (spaceDeriv φ)) (strip T)
  dt : ContinuousOn (Function.uncurry ψ) (strip T)
  bound : ∀ s ∈ Icc (0:ℝ) (T:ℝ), ∀ x, ‖φ s x‖ ≤ C ∧ ‖ψ s x‖ ≤ C ∧ ‖spaceDeriv φ s x‖ ≤ C

end Unified.Mild
