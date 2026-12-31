import Joint.Ramp
import Joint.Limit

open MeasureTheory Filter Set Unified Gaussian Mild SHEClosed.Conditional
open scoped NNReal Topology BoundedContinuousFunction
namespace SHEClosed.Joint
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ω' : Type*} [MeasurableSpace Ω']
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace (E × ℝ)]

/-- Only prelimit paths need an operator. No candidate process on the limit
space is used to obtain the averaged identity. -/
theorem averaged_prelimit
    (X : ∀ n, Ω n → E) (Z : Ω' → E) (read : E → ℝ≥0 → ℝ → ℝ≥0)
    (μ : FiniteMeasure ℝ) (f g : ℝ →ᵇ ℝ) (hf : IsTest f) (hg : ⇑g = deriv (deriv f))
    (Y : ∀ n, Paths.Process (Ω n)) (M : Ω' → ℝ → ℝ)
    (Jn : ∀ n, Test → Ω n → ℝ) (J : ℚ → Ω' → ℝ)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hop : ∀ n T, Operator (P n) (Y n) T (Jn n))
    (hy : ∀ n, ∀ᵐ ω ∂P n, IsCadlag (fun t => Y n t ω))
    (h0 : ∀ n, ∀ᵐ ω ∂P n, Gaussian.pair (Y n 0 ω) f =
      ∫ y, HeatStart.evolve μ (1 / (k n : ℝ)) y * f y)
    (hd : ∀ n, ∀ᵐ p ∂(P n).prod (volume.restrict (Ioi (0 : ℝ))),
      Measurable (read (X n p.1) p.2.toNNReal) ∧
      (Y n p.2.toNNReal p.1 : Measure ℝ) = Paths.densityMeasure (read (X n p.1) p.2.toNNReal))
    (hc : ∀ q : ℚ, 0 < (q : ℝ) →
      Continuous (fun e => ∫ t in (0 : ℝ)..q, driftResidual (pairing read f) (pairing read g) e t))
    (hi : ∀ᵐ ω ∂Q, ∀ N : ℕ, IntervalIntegrable
      (driftResidual (pairing read f) (pairing read g) (Z ω)) volume 0 N)
    (hb : TimeIBP Q M J) (hl : RampLaws P Q X Z (fun n => ramps (Jn n) f) J) :
    ∀ᵐ ω ∂Q, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      pairing read f (Z ω) t = (∫ y, f y ∂μ) +
        1/2 * (∫ s in (0 : ℝ)..t, pairing read g (Z ω) s) + M ω t := by
  refine averaged_identity X Z _ _ (fun n => weakNoise (Y n) f) M _ J (heat_initial μ f k hk)
    ?_ hc hi (fun n => time_ibp_of_operator (hop n) hf (hy n)) hb hl
  intro n
  filter_upwards [Measure.ae_ae_of_ae_prod (hd n),h0 n] with ω h hinit
  have eq (a : ℝ →ᵇ ℝ) : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      Gaussian.pair (Y n s.toNNReal ω) a = pairing read a (X n ω) s := by
    filter_upwards [h] with s hs
    unfold Gaussian.pair
    rw [hs.2,Paths.densityMeasure,integral_withDensity_eq_integral_smul hs.1]
    rfl
  filter_upwards [eq f,ae_restrict_mem measurableSet_Ioi] with t he ht
  have hD : (∫ r in Ioc 0 t, drift (Y n) f ω r) =
      ∫ r in Ioc 0 t, pairing read g (X n ω) r := by
    unfold drift
    rw [← hg]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (eq g))
  rw [weakNoise, hD, he, hinit,intervalIntegral.integral_of_le (mem_Ioi.mp ht).le]
  ring

end SHEClosed.Joint
