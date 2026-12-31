import Unified.Local16.CrossCount

/-! Exponential bound for a jump crossing from strictly below the level.
An earlier visit to the level itself is permitted, but no strict exceedance. -/
open MeasureTheory Set Filter Topology Real Unified.Stable Unified.Stable.Laplace Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P Q : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d w : ℝ}

omit [IsProbabilityMeasure P] in
theorem measured_indicator {G : Set Ω} {g : Ω → ℝ≥0∞} (hg : AEMeasurable g Q)
    (he : g =ᵐ[Q] G.indicator (fun _ => (1:ℝ≥0∞))) :
    (∫⁻ ω, g ω ∂Q) = Q G := by
  apply le_antisymm
  · rw [lintegral_congr_ae he]
    exact lintegral_indicator_one_le G
  · have h := mul_meas_ge_le_lintegral₀ hg 1
    rw [one_mul] at h
    refine (measure_mono_ae ?_).trans h
    filter_upwards [he] with ω hw hω
    simpa only [mem_ofPred_eq,hw,indicator_of_mem hω] using (le_refl (1:ℝ≥0∞))

variable [F.IsComplete P] [F.IsRightContinuous]

theorem gapCross_probability
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (hu : RootBound a P A ξ γ u)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (b : ℝ) (hw : 0 ≤ w) (T : ℝ≥0) :
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    Q (gapCross D Z T b w) ≤ ENNReal.ofReal (exp (-(a.val-1)*w)) * Q (gapCross D Z T b 0) := by
  intro Z Q
  let R := relative A ξ γ X Y u v
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hv := lower_root hξ hγ hx hy ho hu
  have hm := ratio_martingale hA hx hy hu hv d
  have hB := barrier_pred (Z := Z) (F := F) (fun t => (hm.1 t).measurable) b
  have hi := relative_under_bias hA hξ hγ hx hy hu ho hd he T
  have hl : ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, 0 < t → t ≤ T → 0 < Function.leftLim (fun s => Z s ω) t := by
    filter_upwards [(mass_bias hA hx hy hu hv ho hd he T).2.1,
      (ratio_paths hx hy 1).filter_mono hac.ae_le] with ω hp hc t ht hT
    obtain ⟨r,hr,hr'⟩ := hp
    have hk : IsCadlag (massDifference X Y ω) := by simpa only [ratio,div_one] using hc
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
    rw [leftLim_eq_of_tendsto (f := fun s => Z s ω) ((hk.tendsto_nhdsLT_leftLim t).div_const d)]
    exact div_pos (hr.trans_le (hr' _ hT).2) hd
  have h (c : ℝ) (hc : 0 ≤ c) :
      (∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (jumpTest R (barrier Z b) c (ω,p)) ∂D.N ω ∂Q) =
        Q (gapCross D Z T b c) := by
    have hk := jumpTest_pred ha hx hy hB c
    have hu' (z) : jumpTest R (barrier Z b) c z = 0 ∨ jumpTest R (barrier Z b) c z = 1 := by
      unfold jumpTest exceed
      split <;> simp
    refine (lintegral_congr (picked_eq D hk hu' T)).trans ?_
    exact measured_indicator (picked_meas D hk hac T)
      (picked_cross D hac ((ratio_paths hx hy d).filter_mono hac.ae_le)
        hl relative_nonneg (hi.mono fun _ h => h.2) b hc)
  rw [← h w hw,← h 0 le_rfl]
  exact threshold_count ha hA hξ hγ hx hy hu ho hd he hB hw T

end Unified.Local16
