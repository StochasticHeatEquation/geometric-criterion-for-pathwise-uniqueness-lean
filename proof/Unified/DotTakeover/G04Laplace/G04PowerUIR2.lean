import Unified.DotTakeover.G04Laplace.G04SmoothedMomentR2
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 900000
namespace G04.Dual.Grid

/-- Uniform moment truncation for any nonnegative payoff dominated by a
j-th power, where the actual forward q moment has q>j. -/
theorem power_tail {j q M z y : ℝ} (hj : 0 ≤ j) (hq : j < q)
    (hM : 0 < M) (hz : 0 ≤ z) (hy : 0 ≤ y) (hle : y ≤ z^j) :
    y - min y (M^j) ≤ z^q * M^(j-q) := by
  rcases le_or_gt z M with h|h
  · have he := hle.trans (Real.rpow_le_rpow hz h hj)
    rw [min_eq_left he,sub_self]
    exact mul_nonneg (Real.rpow_nonneg hz _) (Real.rpow_nonneg hM.le _)
  have hz' := hM.trans h
  calc
    _ ≤ y := sub_le_self _ (le_min hy (Real.rpow_nonneg hM.le _))
    _ ≤ z^j := hle
    _ = z^q*z^(j-q) := by rw [← Real.rpow_add hz']; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hM h.le (sub_nonpos.mpr hq.le)) (Real.rpow_nonneg hz _)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem moment_tail_integral {j q M K : ℝ} {f Z : Ω → ℝ}
    (hj : 0 ≤ j) (hq : j < q) (hM : 0 < M) (hK : 0 ≤ K)
    (hf : Integrable f P) (hZ : Integrable (fun ω => Z ω ^ q) P)
    (hfn : ∀ ω, 0 ≤ f ω) (hZn : ∀ ω, 0 ≤ Z ω)
    (hle : ∀ ω, f ω ≤ Z ω ^ j) (hbound : (∫ ω, Z ω ^ q ∂P) ≤ K) :
    0 ≤ (∫ ω, f ω ∂P) - ∫ ω, min (f ω) (M^j) ∂P ∧
      (∫ ω, f ω ∂P) - ∫ ω, min (f ω) (M^j) ∂P ≤ K*M^(j-q) := by
  have hm : Integrable (fun ω => min (f ω) (M^j)) P := by
    have hm' : AEMeasurable (fun ω => min (f ω) (M^j)) P :=
      continuous_min.measurable.comp_aemeasurable (hf.aemeasurable.prodMk aemeasurable_const)
    apply hf.mono' hm'.aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_of_nonneg (le_min (hfn ω) (Real.rpow_nonneg hM.le _))]
    exact min_le_left _ _
  refine ⟨sub_nonneg.mpr (integral_mono hm hf (fun _ => min_le_left _ _)),?_⟩
  rw [← integral_sub hf hm]
  refine (integral_mono (hf.sub hm) (hZ.mul_const _) (fun ω => power_tail hj hq hM
    (hZn ω) (hfn ω) (hle ω))).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg hM.le _)

/-- A.e. convergence of nonnegative Laplace-generator payoffs dominated by
strictly lower powers than a uniform q moment implies convergence of
their means. The limiting payoff gets its own corresponding moment bound. -/
theorem mean_tendsto_of_power_moment {j q K : ℝ} {f Z : ℕ → Ω → ℝ} {g Y : Ω → ℝ}
    (hj : 0 ≤ j) (hq : j < q) (hK : 0 ≤ K)
    (hf : ∀ n, Integrable (f n) P) (hg : Integrable g P)
    (hZ : ∀ n, Integrable (fun ω => Z n ω ^ q) P) (hY : Integrable (fun ω => Y ω ^ q) P)
    (hfn : ∀ n ω, 0 ≤ f n ω) (hgn : ∀ ω, 0 ≤ g ω)
    (hZn : ∀ n ω, 0 ≤ Z n ω) (hYn : ∀ ω, 0 ≤ Y ω)
    (hle : ∀ n ω, f n ω ≤ Z n ω ^ j) (hle' : ∀ ω, g ω ≤ Y ω ^ j)
    (hbound : ∀ n, (∫ ω, Z n ω ^ q ∂P) ≤ K) (hbound' : (∫ ω, Y ω ^ q ∂P) ≤ K)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    Tendsto (fun n => ∫ ω, f n ω ∂P) atTop (𝓝 (∫ ω, g ω ∂P)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htail : Tendsto (fun M : ℝ => K*M^(j-q)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hq)).const_mul K
    simpa only [neg_sub,mul_zero] using h
  obtain ⟨M,hM,hsmall⟩ : ∃ M : ℝ, 0 < M ∧ K*M^(j-q) < ε/3 := by
    have he := (htail.eventually (gt_mem_nhds (show (0:ℝ) < ε/3 by positivity))).and (Ioi_mem_atTop (0:ℝ))
    obtain ⟨M,hs,hM⟩ := he.exists
    exact ⟨M,hM,hs⟩
  let cut := fun y : ℝ => min y (M^j)
  have hc (n : ℕ) : AEStronglyMeasurable (fun ω => cut (f n ω)) P :=
    ((continuous_min.comp (continuous_id.prodMk continuous_const)).measurable.comp_aemeasurable
      (hf n).aemeasurable).aestronglyMeasurable
  have hcut : Tendsto (fun n => ∫ ω,cut (f n ω) ∂P) atTop (𝓝 (∫ ω, cut (g ω) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => M^j) hc (integrable_const _)
    · intro n
      exact ae_of_all _ fun ω => by
        unfold cut
        rw [Real.norm_of_nonneg (le_min (hfn n ω) (Real.rpow_nonneg hM.le _))]
        exact min_le_right _ _
    · exact hlim.mono fun ω hw => (continuous_min.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hw
  filter_upwards [(Metric.tendsto_nhds.mp hcut) (ε/3) (by positivity)] with n hn
  have h₁ := moment_tail_integral hj hq hM hK (hf n) (hZ n) (hfn n) (hZn n) (hle n) (hbound n)
  have h₂ := moment_tail_integral hj hq hM hK hg hY hgn hYn hle' hbound'
  rw [Real.dist_eq] at hn ⊢
  have hmid := abs_lt.mp hn
  refine abs_lt.mpr ⟨?_,?_⟩
  · change -(ε:ℝ) < (∫ ω, f n ω ∂P) - ∫ ω, g ω ∂P
    have hm : -(ε/3) < (∫ ω, min (f n ω) (M^j) ∂P) - ∫ ω, min (g ω) (M^j) ∂P := hmid.1
    linarith [h₁.1,h₁.2,h₂.1,h₂.2]
  · change (∫ ω, f n ω ∂P) - ∫ ω, g ω ∂P < ε
    have hm : (∫ ω, min (f n ω) (M^j) ∂P) - ∫ ω, min (g ω) (M^j) ∂P < ε/3 := hmid.2
    linarith [h₁.1,h₁.2,h₂.1,h₂.2]

end G04.Dual.Grid
#print axioms G04.Dual.Grid.power_tail
#print axioms G04.Dual.Grid.moment_tail_integral
#print axioms G04.Dual.Grid.mean_tendsto_of_power_moment
