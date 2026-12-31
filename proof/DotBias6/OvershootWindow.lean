import DotBias6.ThresholdWindow
open MeasureTheory ProbabilityTheory Set Filter Topology Real SheTheorem Unified
open Unified.Local16 Unified.Couple Unified.Stable Unified.Stable.Laplace Unified.BridgeScale
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotBias6
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d c : ℝ} {s t T : ℝ≥0} {B : ℝ≥0 × Ω → ℝ} {w : ℝ}
  [F.IsComplete P] [F.IsRightContinuous]


theorem gapCross_on_window
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (hu : RootBound a P A ξ γ u)
    (ho : ∀ᵐ ω ∂P, ∀ t ≤ T, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (b : ℝ) (hw : 0 ≤ w) :
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    Q (gapCross D Z T b w) ≤ ENNReal.ofReal (exp (-(a.val-1)*w)) * Q (gapCross D Z T b 0) := by
  intro Z Q
  let R := relative A ξ γ X Y u v
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hv := regularized_root_l28 ha (hA.measure_lt_top (μ := volume)).ne hξ
    ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1) hγ.2 hy
  have hm := ratio_martingale_l28 hA hx hy hu hv d
  have hB := barrier_pred (Z := Z) (F := F) (fun t => (hm.1 t).measurable) b
  have hi : ∀ᵐ ω ∂Q, ∀ p : Point, D.N ω {p} ≠ 0 → 0 < p.1 → p.1 ≤ T →
      Z p.1 ω = Function.leftLim (fun t => Z t ω) p.1 *
        (1 + p.2.2 * R ω p.1 p.2.1) := by
    filter_upwards [(mass_bias_on_window ha hA hξ hγ hx hy ho hd he).2.1,
      (relative_jumps_through hξ hγ hx hy ho d).filter_mono hac.ae_le] with ω hw hj p hp ht hT
    obtain ⟨b,hb,hl⟩ := hw
    exact hj p hp ht hT (hb.trans_le (hl _ hT).2)
  have hl : ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, 0 < t → t ≤ T → 0 < Function.leftLim (fun s => Z s ω) t := by
    filter_upwards [(mass_bias_on_window ha hA hξ hγ hx hy ho hd he).2.1,
      (ratio_paths_l28 hx hy 1).filter_mono hac.ae_le] with ω hp hc t ht hT
    obtain ⟨r,hr,hr'⟩ := hp
    have hk : IsCadlag (massDifference X Y ω) := by simpa only [ratio,div_one] using hc
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
    rw [leftLim_eq_of_tendsto (f := fun s => Z s ω) ((hk.tendsto_nhdsLT_leftLim t).div_const d)]
    exact div_pos (hr.trans_le (hr' _ hT).2) hd
  have h (c : ℝ) (hc : 0 ≤ c) :
      (∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (jumpTest R (Unified.Local16.barrier Z b) c (ω,p)) ∂D.N ω ∂Q) =
        Q (gapCross D Z T b c) := by
    have hk := jumpTest_pred_l28 ha hx hy hB c
    have hu' (z) : jumpTest R (Unified.Local16.barrier Z b) c z = 0 ∨ jumpTest R (Unified.Local16.barrier Z b) c z = 1 := by
      unfold jumpTest exceed
      split <;> simp
    refine (lintegral_congr (picked_eq D hk hu' T)).trans ?_
    exact measured_indicator (picked_meas D hk hac T)
      (picked_cross D hac ((ratio_paths_l28 hx hy d).filter_mono hac.ae_le)
        hl relative_nonneg hi b hc)
  rw [← h w hw,← h 0 le_rfl]
  exact threshold_count_on_window ha hA hξ hγ hx hy ho hd he hB hw


theorem first_overshoot_on_window
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t ≤ T, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) :
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    ∀ᵐ b : ℝ ∂volume, 0 < b → ∀ w : ℝ, 0 ≤ w →
      Q (firstOvershoot Z T b w) ≤ ENNReal.ofReal (exp (-(a.val-1)*w)) * Q (logHit Z T b) := by
  intro Z Q
  have hu := regularized_root_l28 ha (hA.measure_lt_top (μ := volume)).ne hξ
    ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1) hγ.2 hx
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hv := regularized_root_l28 ha (hA.measure_lt_top (μ := volume)).ne hξ
    ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1) hγ.2 hy
  have hm := ratio_martingale_l28 hA hx hy hu hv d
  have had : Adapted F Z := fun t => (hm.1 t).measurable
  filter_upwards [typical_levels D had (ratio_paths_l28 hx hy d) hac] with b hl hb w hw
  refine le_trans ?_ ((gapCross_on_window ha hA hξ hγ hx hy hu ho hd he b hw).trans
    (mul_le_mul_right (measure_mono ?_) _))
  · apply measure_mono_ae
    filter_upwards [hl,(mass_bias_on_window ha hA hξ hγ hx hy ho hd he).2.1,
      (ratio_initial_l28 hx hy hd he).filter_mono hac.ae_le,
      (ratio_paths_l28 hx hy d).filter_mono hac.ae_le,
      (ratio_paths_l28 hx hy 1).filter_mono hac.ae_le,
      (ordered_mass_jumps_on_window hξ hγ hx hy ho).filter_mono hac.ae_le] with ω havoid hp h₀ hc hc' hj hω
    obtain ⟨t,hT,hs,ht⟩ := hω
    obtain ⟨r,hr,hr'⟩ := hp
    have hpos (s) (h : s ≤ T) : 0 < Z s ω := div_pos (hr.trans_le (hr' s h).1) hd
    have ht' : 0 < t := by
      by_contra! h
      have heq : t = 0 := nonpos_iff_eq_zero.mp h
      have hz : Z 0 ω = 1 := h₀
      rw [heq,hz,Real.log_one] at ht
      exact (add_pos_of_pos_of_nonneg hb hw).not_gt ht
    have hpre (s) (h : s < t) : Z s ω ≤ exp b :=
      ((Real.log_lt_iff_lt_exp (hpos s (h.le.trans hT))).mp (hs s h)).le
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht'⟩
    have hleft : Function.leftLim (fun s => Z s ω) t ≤ exp b :=
      le_of_tendsto (hc.tendsto_nhdsLT_leftLim t) (eventually_mem_nhdsWithin.mono hpre)
    have hbig := (Real.lt_log_iff_exp_lt (hpos t hT)).mp ht
    have hatom : ∃ p : Point, p.1 = t ∧ D.N ω {p} ≠ 0 := by
      by_contra! hn
      have hk : IsCadlag (massDifference X Y ω) := by simpa only [ratio,div_one] using hc'
      rw [leftLim_eq_of_tendsto (f := fun s => Z s ω) ((hk.tendsto_nhdsLT_leftLim t).div_const d),
        ← sub_eq_zero.mp (hj.2.1 t ht' hn)] at hleft
      exact (hleft.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right hw))).not_gt hbig
    obtain ⟨p,rfl,hn⟩ := hatom
    exact ⟨p,hn,ht',hT,hpre,hleft.lt_of_ne (havoid p hn ht'),hbig⟩
  · rintro ω ⟨p,_,_,hT,_,_,hg⟩
    rw [add_zero] at hg
    exact ⟨p.1,hT,((Real.lt_log_iff_exp_lt ((exp_pos b).trans hg)).mpr hg).le⟩


#print axioms first_overshoot_on_window
end DotBias6
