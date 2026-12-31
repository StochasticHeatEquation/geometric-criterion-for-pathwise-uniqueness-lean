import Unified.DotTakeover.G04Laplace.G04BoundedWeightL1R3
import Unified.DotTakeover.G04Laplace.G04ZeroWeightActualR2
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1000000
namespace G04.Dual.Grid

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Set Ω} {j q K : ℝ}

theorem weightedMean_eq_real (W : Ω → ℝ) (hW : Measurable W)
    (hWn : ∀ ω, W ω ∈ Icc (0:ℝ) 1)
    (u : Ω × S → ℝ) (hu : Measurable u) (hun : ∀ z, 0 ≤ u z)
    (hj : 0 ≤ j) (hq : j < q) (hK : 0 ≤ K) (x : S)
    (hm : (∫⁻ ω, ENNReal.ofReal ((u (ω,x))^q) ∂P) ≤ ENNReal.ofReal K) :
    weightedMean P B W u j x = ∫ ω in B, W ω*(u (ω,x))^j ∂P := by
  have hZ : Measurable (fun ω => u (ω,x)) := hu.comp measurable_prodMk_right
  have hi := (integrable_q_moment hZ (fun ω => hun _) hK hm).1
  have hij : Integrable (fun ω => (u (ω,x))^j) P :=
    integrable_payoff_of_moment hj hq (hZ.pow_const j) (fun ω => Real.rpow_nonneg (hun _) _)
      (fun ω => hun _) (fun _ => le_rfl) hi
  have hw : Integrable (fun ω => W ω*(u (ω,x))^j) P := by
    apply hij.mono' (hW.mul (hZ.pow_const j)).aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      change ‖W ω*(u (ω,x))^j‖ ≤ (u (ω,x))^j
      rw [Real.norm_of_nonneg (mul_nonneg (hWn ω).1 (Real.rpow_nonneg (hun _) _))]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (hun _) _) (hWn ω).2
  unfold weightedMean
  rw [← ofReal_integral_eq_lintegral_ofReal hw.restrict
    (ae_of_all _ fun ω => mul_nonneg (hWn ω).1 (Real.rpow_nonneg (hun _) _)),
    ENNReal.toReal_ofReal (integral_nonneg fun ω => mul_nonneg (hWn ω).1 (Real.rpow_nonneg (hun _) _))]

theorem weightedMean_tendsto_L1 {W : ℕ → Ω → ℝ} {w : Ω → ℝ}
    (hW : ∀ n, Measurable (W n)) (hw : Measurable w)
    (hWn : ∀ n ω, W n ω ∈ Icc (0:ℝ) 1) (hwn : ∀ ω, w ω ∈ Icc (0:ℝ) 1)
    (u : Ω × S → ℝ) (hu : Measurable u) (hun : ∀ z, 0 ≤ u z)
    (hj : 0 ≤ j) (hq : j < q) (hK : 0 ≤ K) (x : S)
    (hm : (∫⁻ ω, ENNReal.ofReal ((u (ω,x))^q) ∂P) ≤ ENNReal.ofReal K)
    (hlim : Tendsto (fun n => ∫ ω, |W n ω-w ω| ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => weightedMean P B (W n) u j x) atTop (𝓝 (weightedMean P B w u j x)) := by
  have hZ : Measurable (fun ω => u (ω,x)) := hu.comp measurable_prodMk_right
  have hi := (integrable_q_moment hZ (fun ω => hun _) hK hm).1
  let f (ω : Ω) := (u (ω,x))^j
  have hij : Integrable f P :=
    integrable_payoff_of_moment hj hq (hZ.pow_const j) (fun ω => Real.rpow_nonneg (hun _) _)
      (fun ω => hun _) (fun _ => le_rfl) hi
  have hfn (ω : Ω) : 0 ≤ f ω := Real.rpow_nonneg (hun _) _
  have hW'i (n : ℕ) : Integrable (fun ω => W n ω*f ω) P := by
    apply hij.mono' ((hW n).mul (hZ.pow_const j)).aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      change ‖W n ω*f ω‖ ≤ f ω
      rw [Real.norm_of_nonneg (mul_nonneg (hWn n ω).1 (hfn ω))]
      exact mul_le_of_le_one_left (hfn ω) (hWn n ω).2
  have hwi : Integrable (fun ω => w ω*f ω) P := by
    apply hij.mono' (hw.mul (hZ.pow_const j)).aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      change ‖w ω*f ω‖ ≤ f ω
      rw [Real.norm_of_nonneg (mul_nonneg (hwn ω).1 (hfn ω))]
      exact mul_le_of_le_one_left (hfn ω) (hwn ω).2
  have ht := bounded_weight_L1_product hW hw hWn hwn hij hfn hlim
  have hD (n : ℕ) :
      |weightedMean P B (W n) u j x-weightedMean P B w u j x| ≤ ∫ ω, |W n ω-w ω| * f ω ∂P := by
    rw [weightedMean_eq_real (W n) (hW n) (hWn n) u hu hun hj hq hK x hm,
      weightedMean_eq_real w hw hwn u hu hun hj hq hK x hm]
    change |(∫ ω in B, W n ω*f ω ∂P)-(∫ ω in B, w ω*f ω ∂P)| ≤ _
    rw [← integral_sub (hW'i n).restrict hwi.restrict]
    have hdiff : (fun ω => |W n ω*f ω-w ω*f ω|) = fun ω => |W n ω-w ω| * f ω := by
      funext ω
      rw [← sub_mul,abs_mul,abs_of_nonneg (hfn ω)]
    calc
      _ ≤ ∫ ω in B, |W n ω*f ω-w ω*f ω| ∂P := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f:=fun ω => W n ω*f ω-w ω*f ω) (μ:=P.restrict B)
      _ ≤ ∫ ω, |W n ω-w ω| * f ω ∂P := by
        rw [← hdiff]
        exact setIntegral_le_integral (((hW'i n).sub hwi).abs) (ae_of_all _ fun ω => abs_nonneg _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun ω => mul_nonneg (abs_nonneg _) (hfn ω))] at hn
  rw [Real.dist_eq]
  exact (hD n).trans_lt hn

end G04.Dual.Grid
#print axioms G04.Dual.Grid.weightedMean_eq_real
#print axioms G04.Dual.Grid.weightedMean_tendsto_L1
