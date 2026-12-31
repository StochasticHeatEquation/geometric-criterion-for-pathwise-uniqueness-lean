import Unified.Theory05.HilbertSlab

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

/-- A common normalization permits both ordinary scalar integrals and
the Gaussian normalization used by Tail.Walsh. -/
theorem Vector.scaled (c : ℝ) (reg : ContinuousEnergy F P) (hQ : Q ≪ P)
    (hv : V.value = Noise.value W K)
    (pk : PredictableField F K) (lk : LocallySquareIntegrable P K)
    (ph : Tail.Pred F H) (lh : ∀ t, ∀ᵐ ω ∂P, Tail.energy H t ω ≠ ∞)
    (hM : ∀ i, ∀ᵐ ω ∂P, ∀ t, ⟪b i,M t ω⟫_ℝ =
      c * localIntegral W (Tail.component_pred b ph i) (Vector.coordinate_local b lh i) t ω)
    (hN : ∀ i, ∀ᵐ ω ∂Q, ∀ t, ⟪b i,N t ω⟫_ℝ =
      c * localIntegral V (Tail.component_pred b ph i)
        (Vector.coordinate_local b (fun t => (lh t).filter_mono hQ.ae_le) i) t ω) :
    ∀ᵐ ω ∂Q, ∀ t, Integrable (Vector.product H K ω) (slab t) ∧
      M t ω = N t ω + c • ∫ z, Vector.product H K ω z ∂slab t := by
  have hi := (Vector.product_paths ph lh pk lk).filter_mono hQ.ae_le
  have he (i : ι) : ∀ᵐ ω ∂Q, ∀ t, ⟪b i,M t ω⟫_ℝ =
      ⟪b i,N t ω⟫_ℝ + c * cov (Tail.component b H i) K t ω := by
    have hs := local_shift W V reg hQ hv pk lk (Tail.component_pred b ph i)
      (Vector.coordinate_local b lh i)
    filter_upwards [(hM i).filter_mono hQ.ae_le,hN i,hs.2.2] with ω h₁ h₂ h₃ t
    rw [h₁ t,h₂ t,(h₃.2 t).2,mul_add]
  filter_upwards [hi,ae_all_iff.mpr he] with ω h hω t
  refine ⟨h t,b.repr.injective ?_⟩
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,inner_add_right,
    inner_smul_right,Vector.read_product b (h t) i,hω i t]

/-- Hilbert integral translation on one full event, with no deterministic
energy budget. The two coordinate identifications may use different
exceptional sets for every basis direction and for the two laws. -/
theorem white_shift_hilbert_pair (reg : ContinuousEnergy F P) (hQ : Q ≪ P)
    (hv : V.value = Noise.value W K)
    (pk : PredictableField F K) (lk : LocallySquareIntegrable P K)
    (ph : Tail.Pred F H) (lh : ∀ t, ∀ᵐ ω ∂P, Tail.energy H t ω ≠ ∞)
    (hM : ∀ i, ∀ᵐ ω ∂P, ∀ t, ⟪b i,M t ω⟫_ℝ =
      localIntegral W (Tail.component_pred b ph i) (Vector.coordinate_local b lh i) t ω)
    (hN : ∀ i, ∀ᵐ ω ∂Q, ∀ t, ⟪b i,N t ω⟫_ℝ =
      localIntegral V (Tail.component_pred b ph i)
        (Vector.coordinate_local b (fun t => (lh t).filter_mono hQ.ae_le) i) t ω) :
    ∀ᵐ ω ∂Q, ∀ t, Integrable (Vector.product H K ω) (slab t) ∧
      M t ω = N t ω + ∫ z, Vector.product H K ω z ∂slab t := by
  simpa only [one_smul] using Vector.scaled (M := M) (N := N) W V b 1 reg hQ hv pk lk ph lh
    (by simpa only [one_mul] using hM) (by simpa only [one_mul] using hN)

end Theory05.Walsh.Shift
