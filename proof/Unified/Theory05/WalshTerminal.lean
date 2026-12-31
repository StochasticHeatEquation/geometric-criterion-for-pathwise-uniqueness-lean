import Unified.Theory05.WalshWeights

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}

variable [IsProbabilityMeasure P] {D : Ω → ℝ} {Z : ℝ≥0 → Ω → ℝ}

theorem Density.nonzero (h : Density D Z F P) (hp : ∀ᵐ ω ∂P, 0 < D ω) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Z t ω ≠ 0 := by
  have hac : P ≪ law P D := withDensity_absolutelyContinuous' h.meas.ennreal_ofReal.aemeasurable
    (hp.mono fun _ hω => (ENNReal.ofReal_pos.mpr hω).ne')
  let A := {ω | P[D | F t] ω = 0}
  have ha : MeasurableSet[F t] A :=
    measurableSet_eq_fun stronglyMeasurable_condExp.measurable measurable_const
  have hz : law P D A = 0 := by
    rw [law,withDensity_apply _ (F.le t A ha),
      ← ofReal_integral_eq_lintegral_ofReal h.integrable.integrableOn (ae_restrict_of_ae h.nonneg),
      ← setIntegral_condExp (F.le t) h.integrable ha]
    have he : P[D | F t] =ᵐ[P.restrict A] (fun _ => 0) := ae_restrict_mem (F.le t A ha)
    rw [integral_congr_ae he,integral_zero,ENNReal.ofReal_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hac hz),h.conditional t] with ω hn he
  rw [← he]
  exact hn

/-- Fix the time horizon before changing law. Z is evaluated at t ∧ T
even if a localization time for the shifted tests occurs earlier. -/
def cap (Z : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) := Z (min t T)

theorem terminal_density (hm : Martingale Z F P) (T : ℝ≥0)
    (hz : Z 0 =ᵐ[P] fun _ => 1) (hn : ∀ᵐ ω ∂P, 0 ≤ Z T ω) :
    Density (Z T) (cap Z T) F P where
  meas := ((hm.1 T).mono (F.le T)).measurable
  nonneg := hn
  integrable := hm.integrable T
  mass := by
    have he := hm.setIntegral_eq (show (0:ℝ≥0) ≤ T from bot_le) MeasurableSet.univ
    simp only [setIntegral_univ] at he
    rw [← he,integral_congr_ae hz]
    simp
  conditional t := by
    unfold cap
    rcases le_total t T with h|h
    · rw [min_eq_left h]
      exact hm.condExp_ae_eq h
    · rw [min_eq_right h,condExp_of_stronglyMeasurable (F.le t)
        ((hm.1 T).mono (F.mono h)) (hm.integrable T)]

variable [F.IsRightContinuous] [F.IsComplete P] (W : WhiteNoise P F)
  {K : Field Ω}

theorem terminal_tests (reg : ContinuousEnergy F P) (B : Fin d → NoiseSet)
    (pk : PredictableField F K) (lk : LocallySquareIntegrable P K)
    (hm : Martingale Z F P) (T : ℝ≥0) (hz : Z 0 =ᵐ[P] fun _ => 1)
    (hp : ∀ᵐ ω ∂P, 0 < Z T ω)
    (hw : ProductLaw (cap Z T) (shifted W B K) B F P)
    (hi : ItoRule F (law P (Z T))) :
    WhiteTests (shifted W B K) B F (law P (Z T)) := by
  have hD := terminal_density hm T hz (hp.mono fun _ hω => hω.le)
  exact product_tests reg W B pk lk hD hi (hD.products (hD.nonzero hp) hw)

#print axioms terminal_tests
end Theory05.Walsh
