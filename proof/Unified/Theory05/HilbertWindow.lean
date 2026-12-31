import Unified.Theory05.HilbertPair
import Unified.TailLocality
import Unified.ConvWalsh

noncomputable section
namespace Theory05.Walsh.Shift
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open scoped NNReal ENNReal InnerProductSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} {F : Filtration ℝ≥0 m}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {ι : Type*} {H : ℝ≥0 → Ω → ℝ → E} {K : Field Ω}
  {M N : ℝ≥0 → Ω → E}

variable [Countable ι] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  [F.IsRightContinuous] [F.IsComplete P] [F.IsComplete Q]
  (W : WhiteNoise P F) (V : WhiteNoise Q F) (b : HilbertBasis ι ℝ E)

/-- Specialization of the shift to Foundation's normalized Walsh
processes. Only the energy on the chosen window is needed. -/
theorem Vector.window_pair (reg : ContinuousEnergy F P) (hQ : Q ≪ P)
    (hv : V.value = Noise.value W K)
    (pk : PredictableField F K) (lk : LocallySquareIntegrable P K)
    {r T : ℝ≥0} (ph : Tail.Pred F H)
    (hf : ∀ᵐ ω ∂P, Tail.clock 2 r T H ω ≠ ∞)
    (hM : Tail.Walsh W b ph hf M)
    (hN : Tail.Walsh V b ph (hf.filter_mono hQ.ae_le) N) :
    ∀ᵐ ω ∂Q, ∀ t, Integrable (Vector.product (Tail.window r T H) K ω) (slab t) ∧
      M t ω = N t ω + Real.sqrt 2 •
        ∫ z, Vector.product (Tail.window r T H) K ω z ∂slab t := by
  have pw : Tail.Pred F (Tail.window r T H) := by
    have he : Tail.mask univ (Tail.window r T H) = Tail.window r T H := by
      funext s ω y
      simp [Tail.mask]
    rw [← he]
    exact ph.mask_window MeasurableSet.univ T
  have lw (t) : ∀ᵐ ω ∂P, Tail.energy (Tail.window r T H) t ω ≠ ∞ := by
    filter_upwards [hf] with ω hh
    rw [Tail.clock_two] at hh
    exact ne_top_of_le_ne_top hh (Tail.energy_window_le r T H t ω)
  apply Vector.scaled W V b (Real.sqrt 2) reg hQ hv pk lk pw lw
  · intro i
    obtain ⟨_,_,hh⟩ := hM.scalarize (b i)
    exact hh
  intro i
  obtain ⟨_,_,hh⟩ := hN.scalarize (b i)
  exact hh

end Theory05.Walsh.Shift
