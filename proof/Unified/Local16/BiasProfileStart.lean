import Unified.Local16.BiasProfileRegression
open MeasureTheory ProbabilityTheory Set Filter Topology Unified Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ} {pi0 : Measure ℝ} [IsProbabilityMeasure pi0] {d : ℝ}

theorem gapProbability_initial (hd : 0 < d)
    (starts : (μ : Measure ℝ) = (ν : Measure ℝ)+ENNReal.ofReal d • pi0)
    {w : Ω} (hx : X 0 w = μ) (hy : Y 0 w = ν) : gapProbability X Y 0 w = pi0 := by
  have e : (gapState X Y 0 w : Measure ℝ) = ENNReal.ofReal d • pi0 := by
    change (X 0 w : Measure ℝ) - (Y 0 w : Measure ℝ) = _
    rw [hx,hy,starts,add_comm,Measure.add_sub_cancel]
  unfold gapProbability
  rw [e]; dsimp only; rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one,smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top,one_smul]

theorem initial_fourth_bound (hd : 0 < d) (ac : Q ≪ P)
    (starts : (μ : Measure ℝ) = (ν : Measure ℝ)+ENNReal.ofReal d • pi0)
    (hx : ∀ᵐ w ∂P, X 0 w = μ) (hy : ∀ᵐ w ∂P, Y 0 w = ν)
    {C : ℝ} {J : ℕ}
    (four : ∫⁻ y, fourthTest y ∂pi0 ≤ ENNReal.ofReal (C*(prefixScale J : ℝ)^2)) :
    ∀ᵐ w ∂Q, normalized X Y 0 fourthTest w ≤ ENNReal.ofReal (C*(prefixScale J : ℝ)^2) := by
  filter_upwards [hx.filter_mono ac.ae_le,hy.filter_mono ac.ae_le] with w h₁ h₂
  rw [normalized_eq_integral,gapProbability_initial hd starts h₁ h₂]
  exact four

end Unified.Local16
#print axioms Unified.Local16.initial_fourth_bound
