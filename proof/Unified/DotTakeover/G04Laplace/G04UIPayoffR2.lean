import Unified.DotTakeover.G04Laplace.G04PowerUIR2
import Unified.DotTakeover.G04Laplace.G04GridDualSumR3
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 900000
namespace G04.Dual.Grid

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem lower_power_le_one_add {x j q : ℝ} (hx : 0 ≤ x) (hj : 0 ≤ j) (hq : j < q) :
    x^j ≤ 1+x^q := by
  rcases le_or_gt x 1 with h|h
  · calc
      _ ≤ 1^j := Real.rpow_le_rpow hx h hj
      _ ≤ _ := by simp [Real.rpow_nonneg hx q]
  · exact (Real.rpow_le_rpow_of_exponent_le h.le hq.le).trans (le_add_of_nonneg_left zero_le_one)

theorem integrable_q_moment {q K : ℝ} {Z : Ω → ℝ} (hm : Measurable Z) (hn : ∀ ω, 0 ≤ Z ω)
    (hK : 0 ≤ K) (hbound : (∫⁻ ω, ENNReal.ofReal (Z ω^q) ∂P) ≤ ENNReal.ofReal K) :
    Integrable (fun ω => Z ω^q) P ∧ (∫ ω, Z ω^q ∂P) ≤ K := by
  have hi : Integrable (fun ω => Z ω^q) P :=
    (lintegral_ofReal_ne_top_iff_integrable (hm.pow_const q).aestronglyMeasurable
      (ae_of_all _ fun ω => Real.rpow_nonneg (hn ω) q)).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound)
  refine ⟨hi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => Real.rpow_nonneg (hn ω) q)] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff hK).mp hbound


theorem integrable_payoff_of_moment {j q : ℝ} {f Z : Ω → ℝ}
    (hj : 0 ≤ j) (hq : j < q) (hm : Measurable f) (hn : ∀ ω, 0 ≤ f ω)
    (hzn : ∀ ω, 0 ≤ Z ω) (hle : ∀ ω, f ω ≤ Z ω^j)
    (hi : Integrable (fun ω => Z ω^q) P) :
    Integrable f P := by
  apply (integrable_const (1:ℝ)).add hi |>.mono' hm.aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_of_nonneg (hn ω)]
  exact (hle ω).trans (lower_power_le_one_add (hzn ω) hj hq)

theorem payoff_lintegral_bound {j q K : ℝ} {f Z : Ω → ℝ}
    (hj : 0 ≤ j) (hq : j < q) (hK : 0 ≤ K) (hzn : ∀ ω, 0 ≤ Z ω)
    (hZ : Measurable Z) (hle : ∀ ω, f ω ≤ Z ω^j)
    (hbound : (∫⁻ ω, ENNReal.ofReal (Z ω^q) ∂P) ≤ ENNReal.ofReal K) :
    (∫⁻ ω, ENNReal.ofReal (f ω) ∂P) ≤ ENNReal.ofReal (1+K) := by
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (1+Z ω^q) ∂P :=
      lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ((hle ω).trans (lower_power_le_one_add (hzn ω) hj hq))
    _ = 1 + ∫⁻ ω, ENNReal.ofReal (Z ω^q) ∂P := by
      simp_rw [ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (hzn _) _)]
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,ENNReal.ofReal_one]
    _ ≤ _ := by rw [ENNReal.ofReal_add zero_le_one hK,ENNReal.ofReal_one]; exact add_le_add_right hbound 1

theorem payoff_lintegral_tendsto {j q K : ℝ} {f Z : ℕ → Ω → ℝ} {g Y : Ω → ℝ}
    (hj : 0 ≤ j) (hq : j < q) (hK : 0 ≤ K)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hZ : ∀ n, Measurable (Z n)) (hY : Measurable Y)
    (hfn : ∀ n ω, 0 ≤ f n ω) (hgn : ∀ ω, 0 ≤ g ω)
    (hZn : ∀ n ω, 0 ≤ Z n ω) (hYn : ∀ ω, 0 ≤ Y ω)
    (hle : ∀ n ω, f n ω ≤ Z n ω^j) (hle' : ∀ ω, g ω ≤ Y ω^j)
    (hbound : ∀ n, (∫⁻ ω, ENNReal.ofReal (Z n ω^q) ∂P) ≤ ENNReal.ofReal K)
    (hbound' : (∫⁻ ω, ENNReal.ofReal (Y ω^q) ∂P) ≤ ENNReal.ofReal K)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (f n ω) ∂P) atTop (𝓝 (∫⁻ ω, ENNReal.ofReal (g ω) ∂P)) := by
  have hiZ (n : ℕ) := integrable_q_moment (hZ n) (hZn n) hK (hbound n)
  have hiY := integrable_q_moment hY hYn hK hbound'
  have hif (n : ℕ) := integrable_payoff_of_moment hj hq (hf n) (hfn n) (hZn n) (hle n) (hiZ n).1
  have hig := integrable_payoff_of_moment hj hq hg hgn hYn hle' hiY.1
  have ht := mean_tendsto_of_power_moment hj hq hK hif hig (fun n => (hiZ n).1) hiY.1
    hfn hgn hZn hYn hle hle' (fun n => (hiZ n).2) hiY.2 hlim
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  have he (n : ℕ) : ENNReal.ofReal (∫ ω, f n ω ∂P) = ∫⁻ ω, ENNReal.ofReal (f n ω) ∂P :=
    ofReal_integral_eq_lintegral_ofReal (hif n) (ae_of_all _ (hfn n))
  have he' := ofReal_integral_eq_lintegral_ofReal hig (ae_of_all _ hgn)
  change Tendsto (fun n => ENNReal.ofReal (∫ ω, f n ω ∂P)) atTop (𝓝 (ENNReal.ofReal (∫ ω, g ω ∂P))) at h
  simpa only [he,he'] using h

end G04.Dual.Grid
#print axioms G04.Dual.Grid.lower_power_le_one_add
#print axioms G04.Dual.Grid.integrable_q_moment
#print axioms G04.Dual.Grid.integrable_payoff_of_moment
#print axioms G04.Dual.Grid.payoff_lintegral_bound
#print axioms G04.Dual.Grid.payoff_lintegral_tendsto
