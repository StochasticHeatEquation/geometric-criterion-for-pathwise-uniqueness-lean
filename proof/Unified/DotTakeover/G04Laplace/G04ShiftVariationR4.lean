import Unified.DotTakeover.G04Laplace.G04ShiftPointwiseR2
open MeasureTheory Set Filter SheTheorem Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional SHEClosed.Weighted
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1000000
namespace SHEClosed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {r : ℝ≥0} {k γ : ℝ} {qs : Set ℝ} {C : ℝ → ℝ}

def shiftedError (P : Measure Ω) (X : Paths.Process Ω) {r : ℝ≥0} (hr : 0 < r)
    (δ : ℝ≥0) (x : ℝ) :=
  ∫⁻ ω, ‖(profile X (hr.trans_le (le_add_of_nonneg_right (bot_le : (0:ℝ≥0) ≤ δ))) x ω:ℝ) -
    back X (r+δ) x r ω‖ₑ ∂P

theorem shiftedError_meas (ha : Adapted F X) (hr : 0 < r) {δ : ℝ≥0} (hδ : 0 < δ) :
    Measurable (shiftedError P X hr δ) := by
  have hrt : r < r+δ := lt_add_of_pos_right _ hδ
  have hu : Measurable (Function.uncurry (profile X (hr.trans_le hrt.le))) :=
    (profile_measurable ha _).mono (MeasurableSpace.prod_mono le_rfl (F.le _)) le_rfl
  have hb := (back_measurable (T:=r+δ) ha hrt).mono
    (MeasurableSpace.prod_mono le_rfl (F.le _)) le_rfl
  have hm : Measurable (Function.uncurry (fun x ω =>
      ‖(profile X (hr.trans_le hrt.le) x ω:ℝ)-back X (r+δ) x r ω‖ₑ)) :=
    ((NNReal.continuous_coe.measurable.comp hu).sub hb).eNorm
  exact hm.lintegral_prod_right' (ν:=P)

/-- The exact signed-measure variation on the original random initial
state at r, without replacing it by a deterministic initial measure. -/
theorem shifted_variation_mean (ha : Adapted F X) (hr : 0 < r) {δ : ℝ≥0} (hδ : 0 < δ)
    (h : ∀ x, TerminalResult P X μ (hr.trans_le (le_add_of_nonneg_right (bot_le : (0:ℝ≥0) ≤ δ))) x k γ qs C)
    (hd : ∀ᵐ ω ∂P, (X (r+δ) ω : Measure ℝ) =
      Paths.densityMeasure (fun x => profile X (hr.trans_le (le_add_of_nonneg_right (bot_le : (0:ℝ≥0) ≤ δ))) x ω)) :
    (∫⁻ ω, variation (X r ω) (X (r+δ) ω) δ ∂P) = ∫⁻ x, shiftedError P X hr δ x := by
  have hrt : r < r+δ := lt_add_of_pos_right _ hδ
  have ht : 0 < r+δ := hr.trans_le hrt.le
  have hu : Measurable (Function.uncurry (profile X ht)) :=
    (profile_measurable ha ht).mono (MeasurableSpace.prod_mono le_rfl (F.le _)) le_rfl
  have hb := (back_measurable (T:=r+δ) ha hrt).mono
    (MeasurableSpace.prod_mono le_rfl (F.le _)) le_rfl
  have hm : Measurable (Function.uncurry (fun x ω =>
      ‖(profile X ht x ω:ℝ)-back X (r+δ) x r ω‖ₑ)) :=
    ((NNReal.continuous_coe.measurable.comp hu).sub hb).eNorm
  unfold shiftedError
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hd,profile_aemass ha ht h] with ω hw hi
  have hmp := hu.comp (measurable_prodMk_right (α:=ℝ) (y:=ω))
  simp only [Function.comp_def,Function.uncurry] at hmp
  have he := variation_eq (X r ω) _ hmp hi hw (NNReal.coe_pos.mpr hδ)
  rw [he]
  congr 1
  funext x
  unfold back
  simp

theorem shiftedError_dominated (hr : 0 < r) {δ : ℝ≥0} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h : ∀ x, TerminalResult P X μ (hr.trans_le (le_add_of_nonneg_right (bot_le : (0:ℝ≥0) ≤ δ))) x k γ qs C)
    (hb : ∀ x, (∫ ω, back X (r+δ) x r ω ∂P) = HeatStart.evolve μ (r+δ) x) (x : ℝ) :
    shiftedError P X hr δ x ≤
      ENNReal.ofReal (2*heatWindowConst r ((r:ℝ)+1)*HeatStart.evolve μ ((r:ℝ)+1) x) := by
  have hrt : r < r+δ := lt_add_of_pos_right _ hδ
  have he := (h x)
  unfold shiftedError
  refine (lintegral_mono (fun ω => eNorm_sub_le)).trans ?_
  rw [lintegral_add_left' he.integrable.aestronglyMeasurable.aemeasurable.eNorm,
    mean_norm he.integrable (fun _ => NNReal.coe_nonneg _) he.mean,
    mean_norm (he.before r hrt) (fun ω => HeatStart.nonneg (X r ω) _ x) (hb x),
    ← ENNReal.ofReal_add (HeatStart.nonneg _ _ _) (HeatStart.nonneg _ _ _),NNReal.coe_add,← two_mul]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (heat_evolve_window_bound μ (NNReal.coe_pos.mpr hr)
    (by exact_mod_cast hrt.le) (by exact_mod_cast add_le_add (le_rfl : r ≤ r) hδ1) x) (by norm_num)

theorem shifted_variation_limit (ha : Adapted F X) (hr : 0 < r)
    (h : ∀ δ : ℝ≥0, 0 < δ → ∀ x,
      TerminalResult P X μ (hr.trans_le (le_add_of_nonneg_right (bot_le : (0:ℝ≥0) ≤ δ))) x k γ qs C)
    (hd : ∀ δ : ℝ≥0, 0 < δ → ∀ᵐ ω ∂P, (X (r+δ) ω : Measure ℝ) =
      Paths.densityMeasure (fun x => profile X (hr.trans_le (le_add_of_nonneg_right (bot_le : (0:ℝ≥0) ≤ δ))) x ω))
    (hb : ∀ δ : ℝ≥0, 0 < δ → ∀ x,
      (∫ ω, back X (r+δ) x r ω ∂P) = HeatStart.evolve μ (r+δ) x)
    (cost : ℝ≥0 → ℝ≥0∞) (hc : Tendsto cost (𝓝[>] 0) (𝓝 0))
    (hcost : ∀ δ : ℝ≥0, 0 < δ → δ ≤ 1 → ∀ x, shiftedError P X hr δ x ≤ cost δ) :
    Tendsto (fun δ : ℝ≥0 => ∫⁻ ω, variation (X r ω) (X (r+δ) ω) δ ∂P) (𝓝[>] 0) (𝓝 0) := by
  let L := (r:ℝ)+1
  let E := fun x => ENNReal.ofReal (2*heatWindowConst r L*HeatStart.evolve μ L x)
  have hL : 0 < L := by unfold L; positivity
  have hpos : ∀ᶠ δ : ℝ≥0 in 𝓝[>] (0:ℝ≥0), 0 < δ ∧ δ ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds (show (0:ℝ≥0)<1 by norm_num))]
      with δ hδ hδ1
    exact ⟨hδ,hδ1.le⟩
  have hfin : (∫⁻ x, E x) ≠ ∞ := by
    unfold E
    have hi := (HeatStart.integrable μ hL).const_mul (2*heatWindowConst r L)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x =>
      mul_nonneg (by unfold heatWindowConst; positivity) (HeatStart.nonneg _ _ _))]
    exact ENNReal.ofReal_ne_top
  have hlim := tendsto_lintegral_filter_of_dominated_convergence (f:=fun _ : ℝ => (0:ℝ≥0∞))
    E (hpos.mono fun δ hδ => shiftedError_meas (P:=P) ha hr hδ.1)
    (hpos.mono fun δ hδ => ae_of_all _ fun x =>
      shiftedError_dominated hr hδ.1 hδ.2 (h δ hδ.1) (hb δ hδ.1) x)
    hfin (ae_of_all _ fun x => tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
      (Eventually.of_forall fun _ => bot_le) (hpos.mono fun δ hδ => hcost δ hδ.1 hδ.2 x))
  rw [lintegral_zero] at hlim
  apply hlim.congr'
  filter_upwards [hpos] with δ hδ
  exact (shifted_variation_mean ha hr hδ.1 (h δ hδ.1) (hd δ hδ.1)).symm

end SHEClosed.Actual
#print axioms SHEClosed.Actual.shiftedError_meas
#print axioms SHEClosed.Actual.shifted_variation_mean
#print axioms SHEClosed.Actual.shiftedError_dominated
#print axioms SHEClosed.Actual.shifted_variation_limit
