/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/SHEClosed/Conditional/Separating.lean. -/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

open MeasureTheory Set Filter
open scoped NNReal ENNReal BoundedContinuousFunction Topology

namespace G17Closed.Conditional

/-- A countable determining family for the jump and predictable-moment
arguments. Approximate indicators of rational closed lower rays with positive
thickening radii tending to zero. -/
public theorem separating_tests : ∃ f : ℕ → ℝ →ᵇ ℝ, ∀ ν ξ : FiniteMeasure ℝ,
    (∀ i, (∫ y, f i y ∂ν) = ∫ y, f i y ∂ξ) → ν = ξ := by
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hp (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let g (q : ℚ) (n : ℕ) := thickenedIndicator (hp n) (Iic (q : ℝ))
  let test (p : ℚ × ℕ) : ℝ →ᵇ ℝ :=
    ⟨⟨fun x => (g p.1 p.2 x).toReal, NNReal.continuous_coe.comp (g p.1 p.2).continuous⟩,
      (g p.1 p.2).map_bounded'⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℕ)
  refine ⟨test ∘ e, ?_⟩
  intro ν ξ h
  have h' (p : ℚ × ℕ) : (∫ y, test p y ∂ν) = ∫ y, test p y ∂ξ := by
    obtain ⟨n, rfl⟩ := he p
    exact h n
  apply FiniteMeasure.toMeasure_injective
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun n => Iic (n : ℝ))
    Real.borel_eq_generateFrom_Iic_rat Real.isPiSystem_Iic_rat ?_ ?_ (fun _ => by finiteness) ?_
  · apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact mem_iUnion.mpr ⟨n, hn.le⟩
  · intro n
    exact mem_iUnion.mpr ⟨(n : ℚ), by simp⟩
  · intro s hs
    obtain ⟨q, hq⟩ := mem_iUnion.mp hs
    rw [mem_singleton_iff.mp hq]
    have lim (μ : FiniteMeasure ℝ) :
        Tendsto (fun n => ∫ y, test (q,n) y ∂μ) atTop
          (𝓝 ((μ : Measure ℝ).real (Iic (q : ℝ)))) :=
      tendsto_integral_thickenedIndicator_of_isClosed (μ : Measure ℝ)
        (F := Iic (q : ℝ)) isClosed_Iic hp ht
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    exact tendsto_nhds_unique (lim ν) ((lim ξ).congr (fun n => (h' (q,n)).symm))

end G17Closed.Conditional
