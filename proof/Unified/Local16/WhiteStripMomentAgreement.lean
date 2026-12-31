import Unified.Local16.WhiteStripMomentClock

/-! Identify the stopped weighted convolution before its random cutoff.
Only countably many deterministic output projections are used. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified.Conv
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Local16.WhiteStripMoment
open Unified.Local17.Short
open Theory05.Walsh.Shift

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P Q : Measure Ω} {T r : ℝ≥0} {D b γ q M K N : ℝ}
  {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
  {A : ℝ →ᵇ ℝ}

open G17Closed.Weighted (before)
variable {J L Y : ℝ≥0 → Ω → Space} {n : ℕ}

omit m in
theorem past_input (hd : 4 ≤ D) (hT : (T:ℝ) < 1) (b γ : ℝ) (u : Paths.Field Ω)
    {z : ℝ} {B : Space →L[ℝ] Space} (hB : Cut z B) :
    past z.toNNReal (Weighted.weight hd hT) B (Damped.input b T γ u) := by
  intro s ω y hs
  rw [Damped.input,Conv.integrand,map_smul,map_smul,map_smul,map_smul]
  suffices h : B (Weighted.weight hd hT (atom T s y)) = 0 by simp [h]
  apply Lp.ext
  filter_upwards [hB (Weighted.weight hd hT (atom T s y)),
    Weighted.weight_atom_ae hd hT s y,Lp.coeFn_zero ℝ 2 (volume : Measure (ℝ × ℝ))]
    with p hp ha hz
  rw [hp,hz]
  by_cases h : p ∈ before z
  · have ht := ((show p.1 < z from h).trans_le (Real.le_coe_toNNReal _)).trans
      (NNReal.coe_lt_coe.mpr hs)
    rw [indicator_of_mem h,ha,
      indicator_of_notMem (show p ∉ Weighted.window s T from fun hv => ht.not_ge hv.1.1.le)]
    rfl
  rw [indicator_of_notMem h]
  rfl

theorem agreement [IsProbabilityMeasure Q] [F.IsComplete Q] [F.IsRightContinuous]
    {V : WhiteNoise Q F} (hd : 4 ≤ D) (hT : (T:ℝ) < 1)
    (hu : Paths.PredictableField F.predictable u)
    {hp : Tail.Pred F (Damped.input b T γ u)}
    {hf : ∀ᵐ ω ∂Q, Tail.clock 2 0 T (Damped.input b T γ u) ω ≠ ∞}
    {hc : Tail.Pred F (clipped hd hT b γ u n)}
    {hk : ∀ᵐ ω ∂Q, Tail.clock 2 0 T (clipped hd hT b γ u n) ω ≠ ∞}
    (j : Tail.Walsh V basis hp hf L) (l : Tail.Walsh V basis hc hk Y) :
    ∀ᵐ ω ∂Q, ∀ᵐ p ∂Weighted.strip 0 (stop D b u T n ω),
      Y T ω p = Weighted.weight hd hT (L T ω) p := by
  choose B hB using fun z : ℚ => output_cut (z:ℝ)
  have h (z : ℚ) : ∀ᵐ ω ∂Q, (z:ℝ).toNNReal ≤ stop D b u T n ω →
      B z (Weighted.weight hd hT (L T ω)) = B z (Y T ω) := by
    have hv := white_agreement (stop_time D b hu T n) (past_input hd hT b γ u (hB z)) j l
    exact hv.mono fun _ hw ht => hw (WithTop.coe_le_coe.mpr ht)
  filter_upwards [ae_all_iff.mpr h] with ω hw
  have ha (z : ℚ) : ∀ᵐ p ∂volume, p.1 < (z:ℝ) → (z:ℝ).toNNReal ≤ stop D b u T n ω →
      Y T ω p = Weighted.weight hd hT (L T ω) p := by
    filter_upwards [hB z (Weighted.weight hd hT (L T ω)),hB z (Y T ω)] with p h₁ h₂ hz ht
    rw [hw z ht,indicator_of_mem (show p ∈ before z from hz)] at h₁
    rw [indicator_of_mem (show p ∈ before z from hz)] at h₂
    exact h₂.symm.trans h₁
  filter_upwards [Control.strip_points _,ae_mono (Control.strip_volume _) (ae_all_iff.mpr ha)] with p hp he
  obtain ⟨z,hz,hz'⟩ := exists_rat_btwn hp.2
  exact he z hz (Real.toNNReal_le_iff_le_coe.mpr hz'.le)

omit m in
theorem strip_bound (hd : 4 ≤ D) (hT : (T:ℝ) < 1)
    (hm : (∫ y, heatKernel D y ∂μ.toMeasure) ≤ M) {ω : Ω}
    (h : Damped.Formula T hT.le μ u A N J L ω)
    (hr : r ≤ T) {Z : Space}
    (he : ∀ᵐ p ∂Weighted.strip 0 r, Z p = Weighted.weight hd hT (L T ω) p) :
    Weighted.l2 r (U D (Damped.rate A T) u ω) ≤ ENNReal.ofReal (2 * Weighted.C * M) + ‖Z‖ₑ := by
  obtain ⟨_,_,_,_,hh⟩ := h
  obtain ⟨f,hf,hn⟩ := Weighted.flow_space hd hT μ hm
  have ha := ae_mono (Control.strip_volume r)
  have hi : ∀ᵐ p ∂Weighted.strip 0 r, U D (Damped.rate A T) u ω p ≤ ‖f p + Z p‖ₑ := by
    filter_upwards [Control.strip_points r,ae_mono (Control.strip_le hr) hh,he,ha hf,
      ha (Weighted.weight_ae hd hT (L T ω))] with p hp hu hz h₁ h₂
    have hs : p ∈ Weighted.window 0 T :=
      ⟨⟨hp.1,hp.2.trans_le (NNReal.coe_le_coe.mpr hr)⟩,trivial⟩
    rw [U,Real.eNorm_eq_ofReal_abs,h₁,indicator_of_mem hs,hz,h₂,indicator_of_mem hs,
      Weighted.flow,← mul_add]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hu.2.2
      (heatKernel_nonneg _ _)).trans (le_abs_self _))
  trans eLpNorm (⇑f + ⇑Z) 2 (Weighted.strip 0 r)
  · have hm' := ((Lp.memLp f).add (Lp.memLp Z)).mono_measure (Control.strip_volume r)
    erw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hm'.aestronglyMeasurable,ENNReal.toReal_ofNat,Weighted.l2]
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by norm_num)
    exact hi.mono fun _ h' => ENNReal.rpow_le_rpow h' (by norm_num)
  · have hfn : ‖f‖ₑ ≤ ENNReal.ofReal (2 * Weighted.C * M) :=
      (ofReal_norm f).symm.le.trans (ENNReal.ofReal_le_ofReal hn)
    rw [Lp.eNorm_def] at hfn
    rw [Lp.eNorm_def]
    exact (eLpNorm_add_le (by norm_num)).trans
      (add_le_add ((eLpNorm_mono_measure _ (Control.strip_volume r)).trans hfn)
        (eLpNorm_mono_measure _ (Control.strip_volume r)))

end Unified.Local16.WhiteStripMoment
