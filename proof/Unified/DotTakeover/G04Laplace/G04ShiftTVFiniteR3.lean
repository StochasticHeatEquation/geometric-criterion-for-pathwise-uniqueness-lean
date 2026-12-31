import Unified.DotTakeover.G04Laplace.G04ShiftTVR3
open MeasureTheory Set Filter SheTheorem Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional SHEClosed.Weighted
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1000000
namespace SHEClosed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {r : ℝ≥0} {k γ : ℝ} {qs : Set ℝ} {C : ℝ → ℝ}

theorem shifted_variation_finite (ha : Adapted F X) (hr : 0 < r) {δ : ℝ≥0} (hδ : 0 < δ)
    (h : ∀ x, TerminalResult P X μ (hr.trans_le (le_add_of_nonneg_right (bot_le : (0:ℝ≥0) ≤ δ))) x k γ qs C)
    (hd : ∀ᵐ ω ∂P, (X (r+δ) ω : Measure ℝ) =
      Paths.densityMeasure (fun x => profile X (hr.trans_le (le_add_of_nonneg_right (bot_le : (0:ℝ≥0) ≤ δ))) x ω))
    (hb : ∀ x, (∫ ω, back X (r+δ) x r ω ∂P) = HeatStart.evolve μ (r+δ) x) :
    (∫⁻ ω, variation (X r ω) (X (r+δ) ω) δ ∂P) ≠ ∞ := by
  rw [shifted_variation_mean ha hr hδ h hd]
  have hrt : r < r+δ := lt_add_of_pos_right _ hδ
  have hbound (x : ℝ) : shiftedError P X hr δ x ≤ ENNReal.ofReal (HeatStart.evolve μ (r+δ) x) +
      ENNReal.ofReal (HeatStart.evolve μ (r+δ) x) := by
    have he := h x
    unfold shiftedError
    refine (lintegral_mono (fun ω => eNorm_sub_le)).trans ?_
    rw [lintegral_add_left' he.integrable.aestronglyMeasurable.aemeasurable.eNorm,
      mean_norm he.integrable (fun _ => NNReal.coe_nonneg _) he.mean,
      mean_norm (he.before r hrt) (fun ω => HeatStart.nonneg (X r ω) _ x) (hb x)]
    simp only [NNReal.coe_add]
    exact le_rfl
  have hbm : Measurable (fun x => ENNReal.ofReal (HeatStart.evolve μ (r+δ) x)) :=
    (Mild.evolve_bounded μ (NNReal.coe_pos.mpr (hr.trans hrt))).1.measurable.ennreal_ofReal
  have hi : Integrable (HeatStart.evolve μ ((r:ℝ)+(δ:ℝ))) := HeatStart.integrable μ (by positivity)
  have hs : (∫⁻ x, ENNReal.ofReal (HeatStart.evolve μ ((r:ℝ)+(δ:ℝ)) x)) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => HeatStart.nonneg _ _ _)]
    exact ENNReal.ofReal_ne_top
  have hfin : (∫⁻ x, ENNReal.ofReal (HeatStart.evolve μ ((r:ℝ)+(δ:ℝ)) x)+ENNReal.ofReal (HeatStart.evolve μ ((r:ℝ)+(δ:ℝ)) x)) ≠ ∞ := by
    rw [lintegral_add_left hbm]
    exact ENNReal.add_ne_top.mpr ⟨hs,hs⟩
  exact ne_top_of_le_ne_top hfin (lintegral_mono hbound)

variable [F.IsComplete P] [F.IsRightContinuous]
    {u : Paths.Field Ω} {W : WhiteNoise P F} {a : Stable.Index} {D : Stable.MarkedPRM a P F}

theorem stable_shifted_variation_finite (h : Stable.LocalWeakSolution D γ μ X u) (r : ℝ≥0)
    {δ : ℝ≥0} (hδ : 0 < δ) :
    (∫⁻ ω, variation (X r ω) (X (r+δ) ω) δ ∂P) ≠ ∞ := by
  by_cases hr : r = 0
  · subst r
    have he : (∫⁻ ω, variation (X 0 ω) (X (0+δ) ω) δ ∂P) = ∫⁻ ω, variation μ (X δ ω) δ ∂P := by
      apply lintegral_congr_ae
      filter_upwards [h.paths.initial] with ω hw
      rw [hw,zero_add]
    rw [he,variation_mean h.paths.adapted hδ (fun x => ((stable_terminal h hδ).2 x).1) (stable_density h hδ)]
    have hq : (1:ℝ) ∈ Ico 1 a.val := ⟨le_rfl,a.property.1⟩
    have hb (x : ℝ) := (error_bounds (ht:=hδ) ((stable_terminal h hδ).2 x).1 hq).2
    have hfin : (∫⁻ x, ENNReal.ofReal (2*HeatStart.evolve μ δ x)) ≠ ∞ := by
      rw [← ofReal_integral_eq_lintegral_ofReal ((HeatStart.integrable μ (NNReal.coe_pos.mpr hδ)).const_mul 2)
        (ae_of_all _ fun x => mul_nonneg (by norm_num) (HeatStart.nonneg _ _ _))]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hfin (lintegral_mono hb)
  · have hr' : 0 < r := pos_of_ne_zero hr
    exact shifted_variation_finite h.paths.adapted hr' hδ
      (fun x => ((stable_terminal h (hr'.trans_le (le_add_of_nonneg_right (bot_le : (0:ℝ≥0) ≤ δ)))).2 x).1)
      (stable_density h (hr'.trans_le (le_add_of_nonneg_right (bot_le : (0:ℝ≥0) ≤ δ))))
      (fun x => stable_before h (lt_add_of_pos_right r hδ) x)

theorem gaussian_shifted_variation_finite (h : Gaussian.WeakSolution W γ μ X u) (r : ℝ≥0)
    {δ : ℝ≥0} (hδ : 0 < δ) :
    (∫⁻ ω, variation (X r ω) (X (r+δ) ω) δ ∂P) ≠ ∞ := by
  by_cases hr : r = 0
  · subst r
    have he : (∫⁻ ω, variation (X 0 ω) (X (0+δ) ω) δ ∂P) = ∫⁻ ω, variation μ (X δ ω) δ ∂P := by
      apply lintegral_congr_ae
      filter_upwards [h.paths.initial] with ω hw
      rw [hw,zero_add]
    rw [he,variation_mean h.paths.adapted hδ (fun x => ((gaussian_terminal h hδ).2 x).1) (gaussian_density h hδ)]
    have hq : (1:ℝ) ∈ Ici 1 := show (1:ℝ) ≤ 1 from le_rfl
    have hb (x : ℝ) := (error_bounds (ht:=hδ) ((gaussian_terminal h hδ).2 x).1 hq).2
    have hfin : (∫⁻ x, ENNReal.ofReal (2*HeatStart.evolve μ δ x)) ≠ ∞ := by
      rw [← ofReal_integral_eq_lintegral_ofReal ((HeatStart.integrable μ (NNReal.coe_pos.mpr hδ)).const_mul 2)
        (ae_of_all _ fun x => mul_nonneg (by norm_num) (HeatStart.nonneg _ _ _))]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hfin (lintegral_mono hb)
  · have hr' : 0 < r := pos_of_ne_zero hr
    exact shifted_variation_finite h.paths.adapted hr' hδ
      (fun x => ((gaussian_terminal h (hr'.trans_le (le_add_of_nonneg_right (bot_le : (0:ℝ≥0) ≤ δ)))).2 x).1)
      (gaussian_density h (hr'.trans_le (le_add_of_nonneg_right (bot_le : (0:ℝ≥0) ≤ δ))))
      (fun x => gaussian_before h (lt_add_of_pos_right r hδ) x)

end SHEClosed.Actual
#print axioms SHEClosed.Actual.shifted_variation_finite
#print axioms SHEClosed.Actual.stable_shifted_variation_finite
#print axioms SHEClosed.Actual.gaussian_shifted_variation_finite
