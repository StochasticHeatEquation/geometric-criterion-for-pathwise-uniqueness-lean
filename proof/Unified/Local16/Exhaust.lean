import Unified.Local16.Test

/-! Passing compensation identities from deterministic finite windows to
unrestricted predictable indicators, allowing infinite expected mass. -/
open MeasureTheory Set Filter Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {k : Ω × Point → ℝ}

namespace Test
def slice (a : Index) (hk : MarkedPredictable F k) (h01 : ∀ z, k z = 0 ∨ k z = 1)
    (n : ℕ) : Test a F where
  k := Signed.restrictKernel a 1 k n
  A := exhaustion a n
  pred := ((Signed.approx a 1 hk).finite n).pred
  binary z := by
    have hb (x) : |k x| ≤ 1 := by rcases h01 x with h|h <;> simp [h]
    rcases Signed.alternatives a hb n z with h|h
    · rw [h]
      exact h01 z
    · exact Or.inl h
  supp z hz := by rw [Signed.restrictKernel, trunc, indicator_of_notMem hz]

theorem slice_mem (a : Index) (hk : MarkedPredictable F k)
    (h01 : ∀ z, k z = 0 ∨ k z = 1) (n : ℕ) (z : Ω × Point)
    (hz : z.2 ∈ spanningSets (intensity a) n) : (slice a hk h01 n).k z = k z := by
  have hb : |k z| ≤ |(1:ℝ)| + (n:ℝ) := by
    rcases h01 z with h|h <;> simp [h]
    positivity
  change Signed.restrictKernel a 1 k n z = k z
  rw [Signed.restrictKernel, trunc, indicator_of_mem (show z.2 ∈ (exhaustion a n).carrier from hz),
    min_eq_right (abs_le.mp hb).2, max_eq_right (abs_le.mp hb).1]

theorem nonneg (w : Test a F) (z) : 0 ≤ w.k z := by
  rcases w.binary z with h|h <;> simp [h]

theorem slice_lintegral (a : Index) (hk : MarkedPredictable F k)
    (h01 : ∀ z, k z = 0 ∨ k z = 1) (n : ℕ) (ω : Ω) (N : Measure Point)
    (b : Point → ℝ) :
    (∫⁻ p in spanningSets (intensity a) n, ENNReal.ofReal (b p * k (ω,p)) ∂N) =
      ∫⁻ p, ENNReal.ofReal (b p * (slice a hk h01 n).k (ω,p)) ∂N := by
  rw [← lintegral_indicator (measurableSet_spanningSets _ _)]
  refine lintegral_congr fun p => ?_
  by_cases hp : p ∈ spanningSets (intensity a) n
  · rw [indicator_of_mem hp, slice_mem a hk h01 n (ω,p) hp]
  · have he : (slice a hk h01 n).k (ω,p) = 0 := (slice a hk h01 n).supp _ hp
    simp [hp, he]

end Test

theorem exhaust_lintegral (a : Index) (Q : Measure Ω) (N : Ω → Measure Point)
    (f : Ω → Point → ℝ≥0∞) (u : ℕ → Ω → ℝ)
    (hi : ∀ n, Integrable (u n) Q) (hp : ∀ n ω, 0 ≤ u n ω)
    (he : ∀ n, ∀ᵐ ω ∂Q, (∫⁻ p in spanningSets (intensity a) n, f ω p ∂N ω) =
      ENNReal.ofReal (u n ω)) :
    (∫⁻ ω, ∫⁻ p, f ω p ∂N ω ∂Q) = ⨆ n, ENNReal.ofReal (∫ ω, u n ω ∂Q) := by
  let v := fun (n : ℕ) (ω : Ω) => ∫⁻ p in spanningSets (intensity a) n, f ω p ∂N ω
  have hm (n) : AEMeasurable (v n) Q :=
    (hi n).aemeasurable.ennreal_ofReal.congr ((he n).mono fun _ h => h.symm)
  have hu (ω) : Monotone fun n => v n ω :=
    fun _ _ h => lintegral_mono_set (monotone_spanningSets _ h)
  have hf (ω) : (∫⁻ p, f ω p ∂N ω) = ⨆ n, v n ω := by
    simpa only [iUnion_spanningSets, Measure.restrict_univ, v] using
      (setLIntegral_iUnion_of_directed (μ := N ω) (f ω)
        (monotone_spanningSets (intensity a)).directed_le)
  simp_rw [hf]
  rw [lintegral_iSup' hm (ae_of_all _ hu)]
  refine iSup_congr fun n => ?_
  exact (lintegral_congr_ae (show v n =ᵐ[Q] fun ω => ENNReal.ofReal (u n ω) from he n)).trans
    (ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (hp n))).symm

end Unified.Local16
