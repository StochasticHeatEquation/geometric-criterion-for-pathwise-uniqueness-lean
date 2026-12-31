import DotBias6.Weak02

/- Unified/Local16/MassBias.lean at 710c9d1, SHA256 b217898ea05d26be843d43ab93c9be6fbce1457e637e17ea8067c611dcfd8a14 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ}

theorem ratio_paths_l28 (hx : L28Jump D (shifted A ξ γ) μ X u)
    (hy : L28Jump D (shifted A ξ γ) ν Y v) (d : ℝ) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => ratio X Y d t ω) := by
  have hm := NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass (Ω := ℝ))
  filter_upwards [hx.paths.cadlag,hy.paths.cadlag] with ω h k
  exact ((h.continuous_comp hm).sub (k.continuous_comp hm)).continuous_comp
    (continuous_id.div_const d)

theorem ratio_initial_l28 (hx : L28Jump D (shifted A ξ γ) μ X u)
    (hy : L28Jump D (shifted A ξ γ) ν Y v) (hd : 0 < d)
    (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) :
    ∀ᵐ ω ∂P, ratio X Y d 0 ω = 1 := by
  filter_upwards [hx.paths.initial,hy.paths.initial] with ω h k
  rw [ratio,massDifference,h,k,he,div_self hd.ne']

variable [F.IsComplete P] [F.IsRightContinuous]

theorem ratio_martingale_l28 (hA : Bornology.IsBounded A)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (hu : RootBound a P A ξ γ u) (hv : RootBound a P A ξ γ v) (d : ℝ) :
    Martingale (ratio X Y d) F P := by
  have he : ratio X Y d = d⁻¹ • (fun t ω => massDifference X Y ω t) := by
    funext t ω
    simp only [ratio,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  rw [he]
  exact (mass_difference_martingale_l28 hA hx hy hu hv).smul _

theorem mass_bias_l28 (hA : Bornology.IsBounded A)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (hu : RootBound a P A ξ γ u) (hv : RootBound a P A ξ γ v)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let Q := Bias.law P (ratio X Y d) T
    IsProbabilityMeasure Q ∧
    (∀ᵐ ω ∂Q, ∃ b : ℝ, 0 < b ∧ ∀ t ≤ T, b ≤ massDifference X Y ω t ∧
        b ≤ Function.leftLim (massDifference X Y ω) t) ∧
    ∀ s ≤ T, ∀ B : Set Ω, MeasurableSet[F s] B → ∀ r : ℝ, 0 ≤ r →
      Q (B ∩ {ω | ∃ t ∈ Icc s T, massDifference X Y ω t < r * massDifference X Y ω s}) ≤
        ENNReal.ofReal r * Q B := by
  intro Q
  have hm := ratio_martingale_l28 hA hx hy hu hv d
  have hn := ratio_nonneg ho hd
  have h0 := ratio_initial_l28 hx hy hd he
  have hc := ratio_paths_l28 hx hy d
  refine ⟨Bias.probability hm hn h0 T,?_,?_⟩
  · have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
    filter_upwards [Bias.positive hm hn hc h0 T,(ratio_paths_l28 hx hy 1).filter_mono hac.ae_le] with ω hw h
    obtain ⟨b,hb,hb'⟩ := hw
    have hk : IsCadlag (massDifference X Y ω) := by
      simpa only [ratio,div_one] using h
    have hl (t) (ht : t ≤ T) := (le_div_iff₀ hd).mp (hb' t ht).1
    refine ⟨b*d,mul_pos hb hd,fun t ht => ⟨hl t ht,?_⟩⟩
    rcases eq_or_lt_of_le (show (0:ℝ≥0) ≤ t from bot_le) with rfl | ht'
    · rw [leftLim_eq_of_isBot (show IsBot (0:ℝ≥0) from isBot_bot)]
      exact hl _ ht
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht'⟩
    exact ge_of_tendsto (hk.tendsto_nhdsLT_leftLim t)
      (mem_of_superset (self_mem_nhdsWithin (s := Iio t)) fun u h => hl u ((show u < t from h).le.trans ht))
  · intro s hs B hB r hr
    refine le_trans ?_ (Bias.passage hm hn (hc.mono fun _ h => h.isRightContinuous) hs hB hr)
    apply measure_mono
    rintro ω ⟨hb,t,ht,h⟩
    refine ⟨hb,t,ht,?_⟩
    rw [ratio,ratio,← mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right hd).mpr h

end Unified.Local16
end
end

/- Unified/Local16/UpperBound.lean at 710c9d1, SHA256 224853c12a6faff99c665cabeab5b3c542542c9446f2128ded9eff26308b66d5 -/
section
open MeasureTheory Set Filter Topology Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ : ℝ}

theorem lower_root_l28 (hξ : 0 < ξ) (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hu : RootBound a P A ξ γ u) : RootBound a P A ξ γ v := by
  have ha := zero_lt_one.trans a.property.1
  have hγ0 := (one_div_pos.mpr ha).le.trans hγ.1
  intro T
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (hu T)
  filter_upwards [current_order_l28 hx.paths hy.paths ho] with ω hw
  apply ENNReal.rpow_le_rpow _ (one_div_pos.mpr ha).le
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (nnreal_time
    (R := fun s => ∀ᵐ y ∂volume, v s ω y ≤ u s ω y) hw)] with s hs
  apply lintegral_mono_ae
  filter_upwards [hs] with y hy
  have hv := (shifted_increment A y hξ hγ0 hγ.2.le (NNReal.coe_nonneg (v s ω y))).1
  rw [show shifted A ξ γ y 0 = 0 by simp [shifted],sub_zero] at hv
  have he := sub_nonneg.mp (shifted_increment A y hξ hγ0 hγ.2.le (NNReal.coe_le_coe.mpr hy)).1
  apply ENNReal.rpow_le_rpow _ ha.le
  rw [Real.eNorm_eq_ofReal_abs,Real.eNorm_eq_ofReal_abs,abs_of_nonneg hv,
    abs_of_nonneg (hv.trans he)]
  exact ENNReal.ofReal_le_ofReal he

end Unified.Local16
end
end

/- Unified/Local16/Relative.lean at 710c9d1, SHA256 5a46bd281ecc72ce1911f104a608003433c88f2acafc8b73ebdb1fa4980b2716 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ}

theorem relative_pred_l28 (ha : MeasurableSet A) (hx : L28Jump D (shifted A ξ γ) μ X u)
    (hy : L28Jump D (shifted A ξ γ) ν Y v) :
    Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => relative A ξ γ X Y u v p.1.2 p.1.1 p.2) := by
  have hm := Clock.measurable_mass
  have hz : Adapted F (fun t w => massDifference X Y w t) :=
    fun t => (hm.comp (hx.paths.adapted t)).sub (hm.comp (hy.paths.adapted t))
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h (w : Paths.Field Ω) (hw : Paths.PredictableField F.predictable w) :
      Measurable (fun p : (ℝ≥0 × Ω) × ℝ => shifted A ξ γ p.2 (w p.1.1 p.1.2 p.2)) := by
    have hv : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => w p.1.1 p.1.2 p.2) := hw
    exact (shifted_measurable ha ξ γ).comp
      (measurable_snd.prodMk (NNReal.continuous_coe.measurable.comp hv))
  exact (((h u hx.paths.predictable).sub (h v hy.paths.predictable)).max measurable_const).div
    ((upperLeft_pred hz).ennreal_toReal.comp measurable_fst)

theorem relative_jumps_l28 [F.IsComplete P] (hξ : 0 < ξ) (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ)) (d : ℝ) :
    ∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → 0 < p.1 →
      0 < Function.leftLim (massDifference X Y ω) p.1 →
      ratio X Y d p.1 ω = Function.leftLim (fun t => ratio X Y d t ω) p.1 *
        (1 + p.2.2 * relative A ξ γ X Y u v ω p.1 p.2.1) := by
  have hγ0 := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).le.trans hγ.1
  filter_upwards [ordered_mass_jumps_l28 hξ hγ hx hy ho,atom_order_l28 D hx.paths hy.paths ho,
    ratio_paths_l28 hx hy 1] with ω hj hu hc
  have hk : IsCadlag (massDifference X Y ω) := by simpa only [ratio,div_one] using hc
  intro p hp ht hpos
  have : (𝓝[<] p.1).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have he := leftLim_eq_of_tendsto (f := fun t => ratio X Y d t ω)
    ((hk.tendsto_nhdsLT_leftLim p.1).div_const d)
  have hg := (regular_gap_bounds (A := A) (u := u) (v := v) (ω := ω) (s := p.1)
    (y := p.2.1) hξ hγ0 hγ.2.le (hu p hp)).1
  have hl := upperLeft_eq (Z := fun t w => massDifference X Y w t) (ω := ω) hk ht
  rw [he,relative,max_eq_left hg,hl,ENNReal.toReal_ofReal hpos.le,ratio,
    sub_eq_iff_eq_add.mp (hj.1 p hp)]
  have alg (b z k : ℝ) (hb : 0 < b) :
      (z * k + b) / d = b / d * (1 + z * (k / b)) := by
    rw [div_eq_mul_inv _ d,div_eq_mul_inv _ d]
    field_simp
    ring
  exact alg _ _ _ hpos

theorem relative_under_bias_l28 [F.IsComplete P] [F.IsRightContinuous]
    (hA : Bornology.IsBounded A) (hξ : 0 < ξ) (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (hu : RootBound a P A ξ γ u)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    ∀ᵐ ω ∂Bias.law P (ratio X Y d) T,
      amplitudeClock a (relative A ξ γ X Y u v) 0 T ω < ∞ ∧
      ∀ p : Point, D.N ω {p} ≠ 0 → 0 < p.1 → p.1 ≤ T →
        ratio X Y d p.1 ω = Function.leftLim (fun t => ratio X Y d t ω) p.1 *
          (1 + p.2.2 * relative A ξ γ X Y u v ω p.1 p.2.1) := by
  have hac : Bias.law P (ratio X Y d) T ≪ P := withDensity_absolutelyContinuous _ _
  have hv := lower_root_l28 hξ hγ hx hy ho hu
  have hpos := (mass_bias_l28 hA hx hy hu hv ho hd he T).2.1
  filter_upwards [hpos,(relative_jumps_l28 hξ hγ hx hy ho d).filter_mono hac.ae_le,
    (gap_clock_l28 hA hx hy).filter_mono hac.ae_le,(ratio_paths_l28 hx hy 1).filter_mono hac.ae_le]
    with ω hw hj hg hc
  obtain ⟨b,hb,hl⟩ := hw
  have hk : IsCadlag (massDifference X Y ω) := by simpa only [ratio,div_one] using hc
  refine ⟨(relative_clock_bound a hk hb (fun t ht => (hl t ht).2)).trans_lt ?_,
    fun p hp ht hT => hj p hp ht (hb.trans_le (hl _ hT).2)⟩
  exact ENNReal.div_lt_top (hg T).ne (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hb _)).ne'

end Unified.Local16
end
end

/- Unified/Local16/JumpFactor.lean at 710c9d1, SHA256 c0ef0bc259a6566398b8038f05b595b4312426a44fb0c230e1f186c01a03e1ea -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Couple
  Unified.Local16.Bias
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ}

theorem jumpFactor_pred_l28 (ha : MeasurableSet A)
    (hx : L28Jump D (shifted A ξ γ) μ X u)
    (hy : L28Jump D (shifted A ξ γ) ν Y v) :
    MarkedPredictable F (jumpFactor A ξ γ X Y u v) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h := (relative_pred_l28 ha hx hy).comp
    (measurable_fst.prodMk (measurable_snd.fst :
      Measurable (fun z : (ℝ≥0 × Ω) × ℝ × ℝ => z.2.1)))
  exact measurable_const.add (measurable_snd.snd.mul h)

variable [F.IsComplete P]

theorem factor_atoms_l28 (hξ : 0 < ξ) (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u)
    (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ)) (hd : 0 < d) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂D.N ω, 0 < leftWeight (ratio X Y d) (ω,p) →
      ratio X Y d p.1 ω = leftWeight (ratio X Y d) (ω,p) * jumpFactor A ξ γ X Y u v (ω,p) := by
  have hz := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a 0)
  filter_upwards [relative_jumps_l28 hξ hγ hx hy ho d,ratio_paths_l28 hx hy 1,unit_singletons D,hz]
    with ω hj hc hu h
  have hk : IsCadlag (massDifference X Y ω) := by simpa only [ratio,div_one] using hc
  filter_upwards [hu,measure_eq_zero_iff_ae_notMem.mp h] with p hp h₀
  have ht : 0 < p.1 := pos_of_ne_zero h₀
  have : (𝓝[<] p.1).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  rw [leftWeight_ratio hk d p ht]
  intro hpos
  have hp' := (lt_max_iff.mp hpos).resolve_right (lt_irrefl _)
  have hm := (div_pos_iff_of_pos_right hd).mp hp'
  rw [max_eq_left hp'.le,hj p (hp.trans_ne one_ne_zero) ht hm,
    leftLim_eq_of_tendsto (f := fun t => ratio X Y d t ω)
      ((hk.tendsto_nhdsLT_leftLim p.1).div_const d)]
  rfl

theorem factor_support_l28 [F.IsRightContinuous] (hA : Bornology.IsBounded A)
    (hξ : 0 < ξ) (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u)
    (hy : L28Jump D (shifted A ξ γ) ν Y v) (hu : RootBound a P A ξ γ u)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    ∀ᵐ ω ∂law P (ratio X Y d) T, ∀ᵐ p ∂(D.N ω).restrict (Laplace.before T),
      0 < leftWeight (ratio X Y d) (ω,p) := by
  have hac : law P (ratio X Y d) T ≪ P := withDensity_absolutelyContinuous _ _
  have hz := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a 0)
  have hv := lower_root_l28 hξ hγ hx hy ho hu
  filter_upwards [(mass_bias_l28 hA hx hy hu hv ho hd he T).2.1,
    (ratio_paths_l28 hx hy 1).filter_mono hac.ae_le,hz.filter_mono hac.ae_le] with ω hw hc h
  obtain ⟨b,hb,hl⟩ := hw
  have hk : IsCadlag (massDifference X Y ω) := by simpa only [ratio,div_one] using hc
  filter_upwards [ae_restrict_mem (Laplace.before_meas T),
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp h)] with p hp ht
  rw [leftWeight_ratio hk d p (pos_of_ne_zero ht)]
  exact lt_of_lt_of_le (div_pos (hb.trans_le (hl p.1 hp).2) hd) (le_max_left ..)

end Unified.Local16
end
end

/- Unified/Local16/MassProject.lean at 710c9d1, SHA256 f980a9f4fc1965cfe63faf96575b7191e5aa6c82c5a21da14e1d56ce3ec43364 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} [F.IsComplete P]

theorem ratio_fixed_l28 (hξ : 0 < ξ) (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ s, (Y s ω : Measure ℝ) ≤ (X s ω : Measure ℝ)) (d : ℝ)
    (t : ℝ≥0) (ht : 0 < t) :
    ∀ᵐ ω ∂P, Function.leftLim (fun r => ratio X Y d r ω) t = ratio X Y d t ω := by
  have hz := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a t)
  filter_upwards [ordered_mass_jumps_l28 hξ hγ hx hy ho,hz,ratio_paths_l28 hx hy 1] with ω hw h hc
  have hk : IsCadlag (massDifference X Y ω) := by simpa only [ratio,div_one] using hc
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have he := sub_eq_zero.mp (hw.2.1 t ht (fun p hp =>
    measure_mono_null (singleton_subset_iff.mpr hp) h))
  rw [leftLim_eq_of_tendsto (f := fun r => ratio X Y d r ω)
    ((hk.tendsto_nhdsLT_leftLim t).div_const d),← he,ratio]

theorem mass_project_mean_l28 [F.IsRightContinuous]
    (hA : Bornology.IsBounded A) (hξ : 0 < ξ) (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (hu : RootBound a P A ξ γ u)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0)
    {k : Ω × Point → ℝ} (hk : MarkedPredictable F k) :
    (∫⁻ ω, ∫⁻ p in Laplace.before T, ENNReal.ofReal (k (ω,p)) ∂intensity a
      ∂Bias.law P (ratio X Y d) T) =
      ∫⁻ ω, ∫⁻ p in Laplace.before T,
        ENNReal.ofReal (Bias.leftWeight (ratio X Y d) (ω,p)) *
        ENNReal.ofReal (k (ω,p)) ∂intensity a ∂P :=
  Bias.project_mean a (ratio_martingale_l28 hA hx hy hu (lower_root_l28 hξ hγ hx hy ho hu) d)
    (ratio_nonneg ho hd) (ratio_initial_l28 hx hy hd he) (ratio_paths_l28 hx hy d)
    (ratio_fixed_l28 hξ hγ hx hy ho d) hk T

end Unified.Local16
end
end

/- Unified/Local16/Peak.lean at 710c9d1, SHA256 1b863e99fed020e2e559978e60b403fb7fe1b0d13d6f623f234d679c2dbb30ce -/
section
open MeasureTheory Set Filter Topology Unified.Stable Unified.Couple Unified.Tail
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {H : Ω → ℝ≥0 → ℝ → ℝ} {I : ℝ≥0 → Ω → ℝ} [F.IsComplete P]

theorem mass_noise_peak_l28 {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
    {A : Set ℝ} {ξ γ : ℝ} (hA : Bornology.IsBounded A)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hu : RootBound a P A ξ γ u) (T : ℝ≥0) :
    (∫⁻ ω, peak (size (massNoise X μ)) T ω ∂P) < ∞ := by
  have hg : driver (fun w s y => shifted A ξ γ y (u s w y)) =
      markTest (shifted A ξ γ) u (fun _ => 1) := by
    funext z
    simp only [driver,markTest,testField,one_mul]
  refine root_peak (H := fun w s y => shifted A ξ γ y (u s w y)) (D := D) ?_ T (hu T)
  rw [hg]
  exact constant_equation_l28 hA hx

end Unified.Local16
end
end

/- Unified/Local16/RatioPeak.lean at 710c9d1, SHA256 a12263f9759624e4651b4a262400d84abd5e3e61f001988dec127ee5157144f8 -/
section
open MeasureTheory Set Filter Topology Unified.Stable Unified.Couple Unified.Tail
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u : Paths.Field Ω} {X Y : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} [F.IsComplete P]

theorem ratio_peak_l28 (hA : Bornology.IsBounded A)
    (hx : L28Jump D (shifted A ξ γ) μ X u)
    (hu : RootBound a P A ξ γ u)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (T : ℝ≥0) :
    (∫⁻ ω, peak (size (ratio X Y d)) T ω ∂P) < ∞ := by
  let C := ENNReal.ofReal (μ.mass : ℝ)
  let U := peak (size (massNoise X μ)) T
  have hne := (ENNReal.ofReal_pos.mpr hd).ne'
  have hfin : (∫⁻ ω, (U ω + C) * (ENNReal.ofReal d)⁻¹ ∂P) < ∞ := by
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hne),
      lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
    exact ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
      ⟨mass_noise_peak_l28 hA hx hu T,ENNReal.ofReal_lt_top⟩)
      (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hne))
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfin
  filter_upwards [ratio_nonneg ho hd] with ω hn
  refine iSup_le fun t => iSup_le fun ht => ?_
  rw [size,Real.eNorm_eq_ofReal_abs,abs_of_nonneg (hn t),ratio,
    ENNReal.ofReal_div_of_pos hd,div_eq_mul_inv]
  refine mul_le_mul_left ?_ _
  have h : ‖massNoise X μ t ω‖ₑ ≤ U ω :=
    le_iSup_of_le t (le_iSup_of_le ht le_rfl)
  rw [Real.eNorm_eq_ofReal_abs] at h
  refine le_trans ?_ (add_le_add_left h C)
  unfold C
  rw [← ENNReal.ofReal_add (abs_nonneg _) (NNReal.coe_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  unfold massDifference massNoise
  linarith [le_abs_self (((X t ω).mass : ℝ) - (μ.mass : ℝ)),NNReal.coe_nonneg (Y t ω).mass]

end Unified.Local16
end
end

/- Unified/Local16/MassCompensator.lean at 710c9d1, SHA256 d8a1b2a0cfced7d7bbe42f9778c7ef085e0b94ee8136977a63b172617103044e -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Couple
  Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} [F.IsComplete P] [F.IsRightContinuous]

theorem mass_compensator_l28 (ha : MeasurableSet A) (hA : Bornology.IsBounded A)
    (hξ : 0 < ξ) (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u)
    (hy : L28Jump D (shifted A ξ γ) ν Y v) (hu : RootBound a P A ξ γ u)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0)
    {k : Ω × Point → ℝ} (hk : MarkedPredictable F k) (h01 : ∀ z, k z = 0 ∨ k z = 1) :
    (∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (k (ω,p)) ∂D.N ω ∂Bias.law P (ratio X Y d) T) =
      ∫⁻ ω, ∫⁻ p in before T,
        ENNReal.ofReal ((1 + p.2.2 * relative A ξ γ X Y u v ω p.1 p.2.1) * k (ω,p))
          ∂intensity a ∂Bias.law P (ratio X Y d) T := by
  have hb := jumpFactor_pred_l28 ha hx hy
  have hv := lower_root_l28 hξ hγ hx hy ho hu
  have hm := ratio_martingale_l28 hA hx hy hu hv d
  have hac : Bias.law P (ratio X Y d) T ≪ P := withDensity_absolutelyContinuous _ _
  refine full_compensation D hac hb T ?_ hk h01
  intro w
  have hw : MarkedPredictable F (fun z => jumpFactor A ξ γ X Y u v z * w.k z) :=
    Measurable.mul hb w.pred
  exact (w.optional_factor D hm (ratio_nonneg ho hd) (ratio_paths_l28 hx hy d)
    (ratio_peak_l28 hA hx hu ho hd T) (factor_support_l28 hA hξ hγ hx hy hu ho hd he T)
    (factor_atoms_l28 hξ hγ hx hy ho hd) hb).trans
      (mass_project_mean_l28 hA hξ hγ hx hy hu ho hd he T hw).symm

end Unified.Local16
end
end

/- Unified/Local16/RegularChange.lean at 710c9d1, SHA256 9baed888ac21ff4611ea0df108bdaf9242b046b4606d152d2cf303892f7f3733 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Couple
  Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} [F.IsComplete P] [F.IsRightContinuous]

theorem regularized_mass_change_l28 (ha : MeasurableSet A) (hA : Bornology.IsBounded A)
    (hξ : 0 < ξ) (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u)
    (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let R := relative A ξ γ X Y u v
    Martingale Z F P ∧ (∀ᵐ ω ∂P, Z 0 ω = 1 ∧ ∀ t, 0 ≤ Z t ω) ∧
    IsProbabilityMeasure Q ∧ (∀ B, MeasurableSet[F 0] B → Q B = P B) ∧
    (∀ᵐ ω ∂Q, ∃ b : ℝ, 0 < b ∧ ∀ t ≤ T, b ≤ massDifference X Y ω t ∧
      b ≤ Function.leftLim (massDifference X Y ω) t) ∧
    (∀ s ≤ T, ∀ B : Set Ω, MeasurableSet[F s] B → ∀ r : ℝ, 0 ≤ r →
      Q (B ∩ {ω | ∃ t ∈ Icc s T, massDifference X Y ω t < r * massDifference X Y ω s}) ≤
        ENNReal.ofReal r * Q B) ∧
    Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => R p.1.2 p.1.1 p.2) ∧
    (∀ ω s y, 0 ≤ R ω s y) ∧
    (∀ᵐ ω ∂Q, amplitudeClock a R 0 T ω < ∞ ∧
      ∀ p : Point, D.N ω {p} ≠ 0 → 0 < p.1 → p.1 ≤ T →
        Z p.1 ω = Function.leftLim (fun t => Z t ω) p.1 * (1 + p.2.2 * R ω p.1 p.2.1)) ∧
    ∀ k : Ω × Point → ℝ, MarkedPredictable F k → (∀ z, k z = 0 ∨ k z = 1) →
      (∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (k (ω,p)) ∂D.N ω ∂Q) =
        ∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal ((1 + p.2.2 * R ω p.1 p.2.1) * k (ω,p))
          ∂intensity a ∂Q := by
  intro Z Q R
  have hu := regularized_root_l28 ha (hA.measure_lt_top (μ := volume)).ne hξ
    ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1) hγ.2 hx
  have hv := lower_root_l28 hξ hγ hx hy ho hu
  have hm := ratio_martingale_l28 hA hx hy hu hv d
  have hn := ratio_nonneg ho hd
  have h₀ := ratio_initial_l28 hx hy hd he
  obtain ⟨hq,hp,hb⟩ := mass_bias_l28 hA hx hy hu hv ho hd he T
  exact ⟨hm,h₀.and hn,hq,fun _ => Bias.original hm hn h₀ T,hp,hb,relative_pred_l28 ha hx hy,
    relative_nonneg,relative_under_bias_l28 hA hξ hγ hx hy hu ho hd he T,
    fun _ => mass_compensator_l28 ha hA hξ hγ hx hy hu ho hd he T⟩

end Unified.Local16
end
end
