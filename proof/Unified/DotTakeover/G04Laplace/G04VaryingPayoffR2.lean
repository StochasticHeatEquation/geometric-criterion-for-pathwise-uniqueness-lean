import Unified.DotTakeover.G04Laplace.G04WeightedMeanL1R2
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1200000
namespace G04.Dual.Grid
open Smooth

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : Set Ω}

/-- Varying original symbol payoff converges in mean under q>j, even
when the bounded Laplace weights converge only in L1. -/
theorem weighted_varying_payoff_tendsto {j q K : ℝ}
    {W : ℕ → Ω → ℝ} {w : Ω → ℝ} {f Z : ℕ → Ω → ℝ} {g Y : Ω → ℝ}
    (hj : 0 ≤ j) (hq : j < q) (hK : 0 ≤ K)
    (hW : ∀ n, Measurable (W n)) (hw : Measurable w)
    (hWn : ∀ n ω, W n ω ∈ Icc (0:ℝ) 1) (hwn : ∀ ω, w ω ∈ Icc (0:ℝ) 1)
    (hWlim : Tendsto (fun n => ∫ ω, |W n ω-w ω| ∂P) atTop (𝓝 0))
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hZ : ∀ n, Measurable (Z n)) (hY : Measurable Y)
    (hfn : ∀ n ω, 0 ≤ f n ω) (hgn : ∀ ω, 0 ≤ g ω)
    (hZn : ∀ n ω, 0 ≤ Z n ω) (hYn : ∀ ω, 0 ≤ Y ω)
    (hle : ∀ n ω, f n ω ≤ Z n ω^j) (hle' : ∀ ω, g ω ≤ Y ω^j)
    (hbound : ∀ n, (∫⁻ ω, ENNReal.ofReal (Z n ω^q) ∂P) ≤ ENNReal.ofReal K)
    (hbound' : (∫⁻ ω, ENNReal.ofReal (Y ω^q) ∂P) ≤ ENNReal.ofReal K)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    Tendsto (fun n => ∫⁻ ω in B, ENNReal.ofReal (W n ω*f n ω) ∂P) atTop
      (𝓝 (∫⁻ ω in B, ENNReal.ofReal (w ω*g ω) ∂P)) := by
  have hiZ (n : ℕ) := integrable_q_moment (hZ n) (hZn n) hK (hbound n)
  have hiY := integrable_q_moment hY hYn hK hbound'
  have hif (n : ℕ) := integrable_payoff_of_moment hj hq (hf n) (hfn n) (hZn n) (hle n) (hiZ n).1
  have hig := integrable_payoff_of_moment hj hq hg hgn hYn hle' hiY.1
  have hmean := mean_tendsto_of_power_moment hj hq hK hif hig (fun n => (hiZ n).1) hiY.1
    hfn hgn hZn hYn hle hle' (fun n => (hiZ n).2) hiY.2 hlim
  have hL1 := scheffe hif hig hfn hgn hlim hmean
  have hWL1 := bounded_weight_L1_product hW hw hWn hwn hig hgn hWlim
  have hprod (n : ℕ) : Integrable (fun ω => W n ω*f n ω) P := by
    apply (hif n).mono' ((hW n).mul (hf n)).aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      change ‖W n ω*f n ω‖ ≤ f n ω
      rw [Real.norm_of_nonneg (mul_nonneg (hWn n ω).1 (hfn n ω))]
      exact mul_le_of_le_one_left (hfn n ω) (hWn n ω).2
  have hprod' : Integrable (fun ω => w ω*g ω) P := by
    apply hig.mono' (hw.mul hg).aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      change ‖w ω*g ω‖ ≤ g ω
      rw [Real.norm_of_nonneg (mul_nonneg (hwn ω).1 (hgn ω))]
      exact mul_le_of_le_one_left (hgn ω) (hwn ω).2
  have hWi (n : ℕ) : Integrable (fun ω => |W n ω-w ω| * g ω) P := by
    apply hig.mono' ((continuous_abs.measurable.comp ((hW n).sub hw)).mul hg).aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      change ‖|W n ω-w ω| * g ω‖ ≤ g ω
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hgn ω))]
      exact mul_le_of_le_one_left (hgn ω) (abs_le.mpr
        ⟨by linarith [(hWn n ω).1,(hwn ω).2],by linarith [(hWn n ω).2,(hwn ω).1]⟩)
  have he (n : ℕ) : |(∫ ω in B, W n ω*f n ω ∂P) - (∫ ω in B, w ω*g ω ∂P)| ≤
      (∫ ω, |f n ω-g ω| ∂P)+(∫ ω, |W n ω-w ω| * g ω ∂P) := by
    rw [← integral_sub (hprod n).restrict hprod'.restrict]
    calc
      _ ≤ ∫ ω in B, |W n ω*f n ω-w ω*g ω| ∂P := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (f:=fun ω => W n ω*f n ω-w ω*g ω) (μ:=P.restrict B)
      _ ≤ ∫ ω, |W n ω*f n ω-w ω*g ω| ∂P :=
        setIntegral_le_integral (((hprod n).sub hprod').abs) (ae_of_all _ fun ω => abs_nonneg _)
      _ ≤ ∫ ω, |f n ω-g ω|+|W n ω-w ω| * g ω ∂P := by
        apply integral_mono (((hprod n).sub hprod').abs) (((hif n).sub hig).abs.add (hWi n))
        intro ω
        change |W n ω*f n ω-w ω*g ω| ≤ |f n ω-g ω|+|W n ω-w ω| * g ω
        calc
          _ = |W n ω*(f n ω-g ω)+(W n ω-w ω)*g ω| := by congr 1; ring
          _ ≤ |W n ω*(f n ω-g ω)|+|(W n ω-w ω)*g ω| := abs_add_le _ _
          _ ≤ _ := by
            rw [abs_mul,abs_mul,abs_of_nonneg (hWn n ω).1,abs_of_nonneg (hgn ω)]
            gcongr
            exact mul_le_of_le_one_left (abs_nonneg _) (hWn n ω).2
      _ = _ := integral_add (((hif n).sub hig).abs) (hWi n)
  have ht : Tendsto (fun n => ∫ ω in B, W n ω*f n ω ∂P) atTop (𝓝 (∫ ω in B, w ω*g ω ∂P)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hsum := hL1.add hWL1
    have hsum' : Tendsto (fun n => (∫ ω, |f n ω-g ω| ∂P)+(∫ ω, |W n ω-w ω| * g ω ∂P)) atTop (𝓝 0) :=
      by simpa only [zero_add] using hsum
    filter_upwards [Metric.tendsto_nhds.mp hsum' ε hε] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (add_nonneg (integral_nonneg fun ω => abs_nonneg _)
      (integral_nonneg fun ω => mul_nonneg (abs_nonneg _) (hgn ω)))] at hn
    rw [Real.dist_eq]
    exact (he n).trans_lt hn
  have h0 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  have he₁ (n : ℕ) : ENNReal.ofReal (∫ ω in B, W n ω*f n ω ∂P) =
      ∫⁻ ω in B, ENNReal.ofReal (W n ω*f n ω) ∂P :=
    ofReal_integral_eq_lintegral_ofReal (hprod n).restrict
      (ae_of_all _ fun ω => mul_nonneg (hWn n ω).1 (hfn n ω))
  have he₂ := ofReal_integral_eq_lintegral_ofReal (hprod'.restrict (s:=B))
    (ae_of_all _ fun ω => mul_nonneg (hwn ω).1 (hgn ω))
  change Tendsto (fun n => ENNReal.ofReal (∫ ω in B, W n ω*f n ω ∂P)) atTop
    (𝓝 (ENNReal.ofReal (∫ ω in B, w ω*g ω ∂P))) at h0
  simpa only [he₁,he₂] using h0

end G04.Dual.Grid
#print axioms G04.Dual.Grid.weighted_varying_payoff_tendsto
