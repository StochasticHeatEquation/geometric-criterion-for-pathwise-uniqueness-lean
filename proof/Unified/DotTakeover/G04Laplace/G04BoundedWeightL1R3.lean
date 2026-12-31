import Unified.DotTakeover.G04Laplace.G04WeightedMeanR3
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1000000
namespace G04.Dual.Grid

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

/-- L1 convergence of bounded Laplace weights is sufficient when they
multiply any fixed integrable nonnegative payoff; pointwise convergence
of those weights is not required. -/
theorem bounded_weight_L1_product {W : ℕ → Ω → ℝ} {w f : Ω → ℝ}
    (hW : ∀ n, Measurable (W n)) (hw : Measurable w)
    (hWn : ∀ n ω, W n ω ∈ Icc (0:ℝ) 1) (hwn : ∀ ω, w ω ∈ Icc (0:ℝ) 1)
    (hf : Integrable f P) (hfn : ∀ ω, 0 ≤ f ω)
    (hlim : Tendsto (fun n => ∫ ω, |W n ω-w ω| ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, |W n ω-w ω| * f ω ∂P) atTop (𝓝 0) := by
  have hD (n : ℕ) (ω : Ω) : |W n ω-w ω| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(hWn n ω).1,(hwn ω).2],by linarith [(hWn n ω).2,(hwn ω).1]⟩
  have hi (n : ℕ) : Integrable (fun ω => |W n ω-w ω|) P := by
    apply (integrable_const (1:ℝ)).mono' (continuous_abs.measurable.comp ((hW n).sub hw)).aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      change ‖|W n ω-w ω|‖ ≤ 1
      rw [Real.norm_eq_abs,abs_abs]; exact hD n ω
  have hprod (n : ℕ) : Integrable (fun ω => |W n ω-w ω| * f ω) P := by
    apply hf.mono' ((continuous_abs.measurable.comp ((hW n).sub hw)).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    exact ae_of_all _ fun ω => by
      change ‖|W n ω-w ω| * f ω‖ ≤ f ω
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hfn ω))]
      exact mul_le_of_le_one_left (hfn ω) (hD n ω)
  let c (m : ℕ) (ω : Ω) := min (f ω) (m+1:ℝ)
  have hc (m : ℕ) : Integrable (c m) P := by
    apply hf.mono' ((continuous_min.measurable.comp_aemeasurable (hf.aemeasurable.prodMk aemeasurable_const))).aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      change ‖min (f ω) (m+1:ℝ)‖ ≤ f ω
      rw [Real.norm_of_nonneg (le_min (hfn ω) (by positivity))]
      exact min_le_left _ _
  have hcut : Tendsto (fun m : ℕ => ∫ ω, c m ω ∂P) atTop (𝓝 (∫ ω, f ω ∂P)) := by
    apply tendsto_integral_of_dominated_convergence f (fun m => (hc m).aestronglyMeasurable) hf
    · intro m
      exact ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (le_min (hfn ω) (by positivity))]
        exact min_le_left _ _
    · filter_upwards with ω
      obtain ⟨N,hN⟩ := exists_nat_ge (f ω)
      have he : ∀ᶠ m : ℕ in atTop, f ω ≤ (m+1:ℝ) := by
        filter_upwards [eventually_ge_atTop N] with m hm
        exact hN.trans (by exact_mod_cast (Nat.le_trans hm (Nat.le_succ m)))
      exact tendsto_const_nhds.congr' (he.mono fun m hm => by change f ω = min (f ω) (m+1:ℝ); rw [min_eq_left hm])
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m,hm⟩ := ((Metric.tendsto_nhds.mp hcut) (ε/2) (by positivity)).exists
  rw [Real.dist_eq] at hm
  have htail : (∫ ω, f ω ∂P)-(∫ ω, c m ω ∂P) < ε/2 := by linarith [(abs_lt.mp hm).1]
  have ht : Tendsto (fun n => (m+1:ℝ)*(∫ ω, |W n ω-w ω| ∂P)) atTop (𝓝 0) :=
    by simpa only [mul_zero] using hlim.const_mul (m+1:ℝ)
  filter_upwards [(Metric.tendsto_nhds.mp ht) (ε/2) (by positivity)] with n hn
  have hle : (∫ ω, |W n ω-w ω| * f ω ∂P) ≤
      (m+1:ℝ)*(∫ ω, |W n ω-w ω| ∂P) + (∫ ω,f ω ∂P)-(∫ ω,c m ω ∂P) := by
    calc
      _ ≤ ∫ ω, (m+1:ℝ)*|W n ω-w ω|+(f ω-c m ω) ∂P := by
        apply integral_mono (hprod n) (((hi n).const_mul _).add (hf.sub (hc m)))
        intro ω
        have h1 := mul_le_mul_of_nonneg_left (show c m ω ≤ (m+1:ℝ) from min_le_right _ _) (abs_nonneg (W n ω-w ω))
        have h2 := mul_le_of_le_one_left (sub_nonneg.mpr (show c m ω ≤ f ω from min_le_left _ _)) (hD n ω)
        change |W n ω-w ω| * f ω ≤ (m+1:ℝ)*|W n ω-w ω|+(f ω-c m ω)
        nlinarith
      _ = (∫ ω, (m+1:ℝ)*|W n ω-w ω| ∂P)+(∫ ω, f ω-c m ω ∂P) :=
        integral_add ((hi n).const_mul (m+1:ℝ)) (hf.sub (hc m))
      _ = _ := by rw [integral_const_mul,integral_sub hf (hc m)]; ring
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun ω => mul_nonneg (abs_nonneg _) (hfn ω))]
  linarith

end G04.Dual.Grid
#print axioms G04.Dual.Grid.bounded_weight_L1_product
