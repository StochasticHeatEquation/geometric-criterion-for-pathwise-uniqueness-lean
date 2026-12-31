import DotBias6.Weak08

/- Unified/Local16/LogSecond.lean at 710c9d1, SHA256 7fcfe25e3669980c26ece6ba687eb8df9bb92545bc56ead238ce44d411e8121d -/
section
open ProbabilityTheory MeasureTheory Set Filter Topology Real Unified.Stable Unified.Stable.Laplace Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ}

theorem log_second_l28 [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    {s t T : ℝ≥0} {B : Set Ω} (hst : s ≤ t) (ht : t ≤ T) (hb : MeasurableSet[F s] B) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let L := driftCorrected a Z R
    let K := fun r ω => (amplitudeClock a R 0 r ω).toReal
    MemLp (fun ω => L t ω - L s ω) 2 (Q.restrict B) ∧
    (∫ ω in B, (L t ω - L s ω)^2 ∂Q) ≤ c₂ a * ∫ ω in B, K t ω - K s ω ∂Q := by
  intro R Z Q L K
  let M := fun r ω => massDifference X Y ω r
  have hp := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1
  have hu := regularized_root_l28 ha (hA.measure_lt_top (μ := volume)).ne hξ hp hγ.2 hx
  have hv := lower_root_l28 hξ hγ hx hy ho hu
  have hm : Martingale M F P := mass_difference_martingale_l28 hA hx hy hu hv
  have hn : ∀ᵐ ω ∂P, ∀ r, 0 ≤ M r ω := by
    simpa only [ratio,div_one,M] using ratio_nonneg ho zero_lt_one
  have hz : Martingale Z F P := ratio_martingale_l28 hA hx hy hu hv d
  obtain ⟨hq,hL,_,hi,_⟩ := log_martingale_l28 ha hA hξ hγ hx hy ho hd he T
  have : IsProbabilityMeasure Q := hq
  have hs := hst.trans ht
  have hil (r) (hr : r ≤ T) : Integrable (L r) Q := by
    simpa only [min_eq_left hr] using hL.integrable r
  have heq : (∫ ω in B, L t ω - L s ω ∂Q) = 0 := by
    rw [integral_sub (hil t ht).integrableOn (hil s hs).integrableOn,sub_eq_zero]
    simpa only [min_eq_left hs,min_eq_left ht] using (hL.setIntegral_eq hst hb).symm
  refine second_limit ((hil t ht).sub (hil s hs)).integrableOn
    ((hi t ht).sub (hi s hs)).integrableOn heq ?_
  intro η hη hη'
  let q := 1 - η
  have hq₁ : 0 < q := sub_pos.mpr hη'
  have hq₂ : q < 1 := sub_lt_self _ hη
  have hdis : Dissipates F P (powerMass M q) (fracCost a q R) :=
    fun _ _ h _ hB => fraction_balance_l28 ha hA hξ hγ hx hy ho hq₁ hq₂ h hB
  have hgood : ∀ᵐ ω ∂Q, 0 < M s ω ∧ 0 < M t ω ∧ amplitudeClock a R 0 t ω < ∞ := by
    filter_upwards [(mass_bias_l28 hA hx hy hu hv ho hd he T).2.1,
      relative_under_bias_l28 hA hξ hγ hx hy hu ho hd he T] with ω hpos hfin
    obtain ⟨b,hb',hl⟩ := hpos
    exact ⟨hb'.trans_le (hl _ hs).1,hb'.trans_le (hl _ ht).1,
      (lintegral_mono_set (Ioc_subset_Ioc_right ht)).trans_lt hfin.1⟩
  have h := damped_transfer hq₁ hq₂ hd (fun r => (hm.1 r).measurable) hn hz
    (relative_driver_pred_l28 ha hx hy) hdis hst ht hb hgood
  rw [Measure.restrict_apply_univ]
  simp only [show 1-q = η by unfold q; ring] at h
  exact h

end Unified.Local16
end
end

/- Unified/Local16/ExactSecond.lean at 710c9d1, SHA256 47642c1eb8e024c4bd7bff6e4bf3d576a1d344c7926726a56d30b51e23dbe237 -/
section
open ProbabilityTheory MeasureTheory Set Filter Topology Real Unified.Stable Unified.Stable.Laplace Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ}

theorem log_two_l28 [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let L := fun t => driftCorrected a Z R (min t T)
    ∀ t, MemLp (L t) 2 Q := by
  intro R Z Q L t
  have h₀ := (log_martingale_l28 ha hA hξ hγ hx hy ho hd he T).2.2.1
  have hi := (log_second_l28 ha hA hξ hγ hx hy ho hd he
    (show (0:ℝ≥0) ≤ min t T from bot_le) (min_le_right ..) MeasurableSet.univ).1
  rw [Measure.restrict_univ] at hi
  refine hi.ae_eq (h₀.mono fun ω h => ?_)
  rw [h,sub_zero]

theorem exact_second_l28 [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    {s t T : ℝ≥0} {B : Set Ω} (hst : s ≤ t) (ht : t ≤ T) (hb : MeasurableSet[F s] B) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let L := driftCorrected a Z R
    let K := fun r ω => (amplitudeClock a R 0 r ω).toReal
    (∫ ω in B, (L t ω - L s ω)^2 ∂Q) = c₂ a * ∫ ω in B, K t ω - K s ω ∂Q := by
  intro R Z Q L K
  have hs := hst.trans ht
  obtain ⟨hq,hm,_,hi,_⟩ := log_martingale_l28 ha hA hξ hγ hx hy ho hd he T
  have : IsProbabilityMeasure Q := hq
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  let U := fun r => L (min r T)
  have hc : ∀ᵐ ω ∂Q, IsCadlag (fun r => U r ω) :=
    (log_actual_l28 ha hA hξ hγ hx hy ho hd he T).mono fun _ h => h.1
  have h₂ := log_two_l28 ha hA hξ hγ hx hy ho hd he T
  have hlow := mesh_lower D hac hm (fun r _ => h₂ r) hc hst hb
  have hj := ((log_variation_l28 ha hA hξ hγ hx hy ho hd he T).1 _ (window_pred hb t)).2
  have hB := F.le _ _ hb
  rw [window_jumps D _ s ht,window_clock a _ s ht,lintegral_indicator hB,
    lintegral_indicator hB] at hj
  have hfin : ∀ᵐ ω ∂Q, amplitudeClock a R 0 t ω < ∞ := by
    have hp := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1
    have hu := regularized_root_l28 ha (hA.measure_lt_top (μ := volume)).ne hξ hp hγ.2 hx
    filter_upwards [relative_under_bias_l28 hA hξ hγ hx hy hu ho hd he T] with ω hw
    exact (lintegral_mono_set (Ioc_subset_Ioc_right ht)).trans_lt hw.1
  have heq := clock_increment (B := B) hst hfin (fun r hr => hi r (hr.trans ht))
  have hpos := (log_constants a).1.le.trans (log_constants a).2
  refine le_antisymm (log_second_l28 ha hA hξ hγ hx hy ho hd he hst ht hb).2 ?_
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun ω => sq_nonneg _)).mp
  rw [ENNReal.ofReal_mul hpos,heq]
  have h' := hj.symm.le.trans hlow
  simp only [min_eq_left hs,min_eq_left ht] at h'
  exact h'

end Unified.Local16
end
end

/- Unified/Local16/Bracket.lean at 710c9d1, SHA256 16b4fa7c1969ed380dc84c9584d5e8c134e8bee39b24a94ce95a8dcb77d69292 -/
section
open ProbabilityTheory MeasureTheory Set Filter Topology Real Unified.Stable Unified.Stable.Laplace Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ}

theorem log_bracket_l28 [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let L := fun t => driftCorrected a Z R (min t T)
    let H := fun r ω => c₂ a * (amplitudeClock a R 0 (min r T) ω).toReal
    IsProbabilityMeasure Q ∧ Martingale L F Q ∧ (∀ᵐ ω ∂Q, L 0 ω = 0) ∧
      (∀ t, MemLp (L t) 2 Q) ∧ (∀ ω, H 0 ω = 0) ∧
      Measurable[F.predictable] (fun p : ℝ≥0 × Ω => H p.1 p.2) ∧
      (∀ᵐ ω ∂Q, Continuous (fun t => H t ω) ∧ Monotone (fun t => H t ω)) ∧
      Martingale (fun t ω => (L t ω)^2 - H t ω) F Q := by
  intro R Z Q L H
  let V := driftCorrected a Z R
  let K := fun r ω => (amplitudeClock a R 0 r ω).toReal
  have hp := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1
  have hu := regularized_root_l28 ha (hA.measure_lt_top (μ := volume)).ne hξ hp hγ.2 hx
  have hv := lower_root_l28 hξ hγ hx hy ho hu
  have hz : Martingale Z F P := ratio_martingale_l28 hA hx hy hu hv d
  have hR := relative_driver_pred_l28 ha hx hy
  have hk := clock_adapted hR a
  obtain ⟨hq,hm,h₀,hi,_⟩ := log_martingale_l28 ha hA hξ hγ hx hy ho hd he T
  have : IsProbabilityMeasure Q := hq
  have h₂ : ∀ t, MemLp (L t) 2 Q := log_two_l28 ha hA hξ hγ hx hy ho hd he T
  refine ⟨hq,hm,by simpa [L] using h₀,h₂,?_,?_,?_,?_⟩
  · intro ω
    simp [H,amplitudeClock]
  · exact measurable_const.mul (clock_past hR a T).ennreal_toReal
  · have hf : Measurable (powerRate a R) :=
      (rate_predictable a hR).mono (SheTheorem.predictable_le_ambient F) le_rfl
    filter_upwards [relative_under_bias_l28 hA hξ hγ hx hy hu ho hd he T] with ω hw
    refine ⟨continuous_const.mul (cum_continuous (T := T) (f := fun r => powerRate a R (r,ω))
      (hf.comp measurable_prodMk_right) hw.1),?_⟩
    intro s t hst
    apply mul_le_mul_of_nonneg_left _ ((log_constants a).1.le.trans (log_constants a).2)
    have hfin : amplitudeClock a R 0 (min t T) ω < ∞ :=
      (lintegral_mono_set (Ioc_subset_Ioc_right (min_le_right ..))).trans_lt hw.1
    exact ENNReal.toReal_mono hfin.ne (lintegral_mono_set
      (Ioc_subset_Ioc_right (min_le_min hst le_rfl)))
  · let Y := fun t ω => (V t ω)^2 - c₂ a * K t ω
    have had : Adapted F V := fun t =>
      (hz.1 t).measurable.log.sub (measurable_const.mul (hk t).ennreal_toReal)
    have hY : Adapted F Y := fun t =>
      ((had t).pow_const 2).sub (measurable_const.mul (hk t).ennreal_toReal)
    have hl (t) (ht : t ≤ T) : Integrable (fun ω => (V t ω)^2) Q := by
      have h : MemLp (V t) 2 Q := by simpa only [L,min_eq_left ht] using h₂ t
      exact (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h
    have hd' (t) (ht : t ≤ T) : Integrable (fun ω => c₂ a * K t ω) Q := (hi t ht).const_mul _
    refine horizon_martingale hY (fun t ht => (hl t ht).sub (hd' t ht)) ?_
    intro s t hst ht B hB
    have hs := hst.trans ht
    have hj := mg_square hm (h₂ s) (h₂ t) hst hB
    simp only [min_eq_left hs,min_eq_left ht] at hj
    have hj' : (∫ ω in B, (V t ω)^2 ∂Q) - (∫ ω in B, (V s ω)^2 ∂Q) =
        c₂ a * ∫ ω in B, K t ω - K s ω ∂Q :=
      hj.symm.trans (exact_second_l28 ha hA hξ hγ hx hy ho hd he hst ht hB)
    rw [integral_sub (show Integrable (K t) (Q.restrict B) from (hi t ht).integrableOn)
      (show Integrable (K s) (Q.restrict B) from (hi s hs).integrableOn),mul_sub] at hj'
    unfold Y
    rw [integral_sub (hl t ht).integrableOn (hd' t ht).integrableOn,
      integral_sub (hl s hs).integrableOn (hd' s hs).integrableOn,integral_const_mul,integral_const_mul]
    linarith

end Unified.Local16
end
end

/- Unified/Local16/ConditionalTail.lean at 710c9d1, SHA256 fb0e70a7dba45046819e88a9fff976afa17d58e1afbb89f761ba722db4e23b87 -/
section
open ProbabilityTheory MeasureTheory Set Filter Topology Real Unified.Stable Unified.Stable.Laplace Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ}

theorem tail_of_rate_l28 [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    {s t T : ℝ≥0} {B : Set Ω} (hst : s ≤ t) (ht : t ≤ T) (hb : MeasurableSet[F s] B)
    {q : ℝ} (hq : 0 < q) (hq' : q < 1) (hr : (1-q) * (c₁ a/2) < fracRate a q) (z : ℝ) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let L := driftCorrected a Z R
    let K := fun r ω => (amplitudeClock a R 0 r ω).toReal
    Q (B ∩ {ω | z < -(L t ω - L s ω) - (c₁ a/2)*(K t ω - K s ω)}) ≤
      ENNReal.ofReal (exp (-(1-q)*z)) * Q B := by
  intro R Z Q L K
  let M := fun r ω => massDifference X Y ω r
  have hp := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1
  have hu := regularized_root_l28 ha (hA.measure_lt_top (μ := volume)).ne hξ hp hγ.2 hx
  have hv := lower_root_l28 hξ hγ hx hy ho hu
  have hm : Martingale M F P := mass_difference_martingale_l28 hA hx hy hu hv
  have hn : ∀ᵐ ω ∂P, ∀ r, 0 ≤ M r ω := by
    simpa only [ratio,div_one,M] using ratio_nonneg ho zero_lt_one
  have hz : Martingale Z F P := ratio_martingale_l28 hA hx hy hu hv d
  have hdis : Dissipates F P (powerMass M q) (fracCost a q R) :=
    fun _ _ h _ hB => fraction_balance_l28 ha hA hξ hγ hx hy ho hq hq' h hB
  refine tail_transfer hq hq' hr hd (fun r => (hm.1 r).measurable) hn hz
    (relative_driver_pred_l28 ha hx hy) hdis hst ht hb z ?_
  filter_upwards [(mass_bias_l28 hA hx hy hu hv ho hd he T).2.1,
    relative_under_bias_l28 hA hξ hγ hx hy hu ho hd he T] with ω hpos hfin
  obtain ⟨b,hb',hl⟩ := hpos
  exact ⟨hb'.trans_le (hl _ (hst.trans ht)).1,hb'.trans_le (hl _ ht).1,
    (lintegral_mono_set (Ioc_subset_Ioc_right ht)).trans_lt hfin.1⟩

theorem conditional_tail_l28 [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    {s t T : ℝ≥0} {B : Set Ω} (hst : s ≤ t) (ht : t ≤ T) (hb : MeasurableSet[F s] B)
    (z : ℝ) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let L := driftCorrected a Z R
    let K := fun r ω => (amplitudeClock a R 0 r ω).toReal
    Q (B ∩ {ω | z < -(L t ω - L s ω) - (c₁ a/2)*(K t ω - K s ω)}) ≤
      ENNReal.ofReal (exp (-tailExponent a*z)) * Q B := by
  obtain ⟨hq,hq',hr⟩ := (fracRate_exists a).choose_spec
  exact tail_of_rate_l28 ha hA hξ hγ hx hy ho hd he hst ht hb hq hq' hr z

end Unified.Local16
end
end

/- Unified/Local16/SourceTail.lean at 710c9d1, SHA256 015f1d121f549ee0a594a88afb1eedd0e5c52a3f5d85adafe790576fcfee9762 -/
section
open ProbabilityTheory MeasureTheory Set Filter Topology Real Unified.Stable Unified.Stable.Laplace Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ}

theorem source_tail_l28 [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    {s t T : ℝ≥0} {B : Set Ω} (hst : s ≤ t) (ht : t ≤ T) (hb : MeasurableSet[F s] B) (z : ℝ) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let L := driftCorrected a Z R
    let K := fun r ω => (amplitudeClock a R 0 r ω).toReal
    Q (B ∩ {ω | z < -(L t ω - L s ω) - (c₁ a/2)*(K t ω - K s ω)}) ≤
      ENNReal.ofReal (exp (-(c₁ a/c₂ a)*z)) * Q B := by
  intro R Z Q L K
  let c := c₁ a / c₂ a
  have h₂ := (log_constants a).1.trans_le (log_constants a).2
  have hc : 0 < c := div_pos (log_constants a).1 h₂
  have hc₁ : c ≤ 1 := (div_le_one h₂).mpr (log_constants a).2
  have hf : Continuous (fun η : ℝ => exp (-η*z)) := by fun_prop
  have hl := ENNReal.tendsto_ofReal ((hf.tendsto c).mono_left
    (nhdsWithin_le_nhds (s := Iio c)))
  refine ge_of_tendsto (ENNReal.Tendsto.mul_const (b := Q B) hl
    (Or.inl (ENNReal.ofReal_pos.mpr (exp_pos _)).ne')) ?_
  filter_upwards [self_mem_nhdsWithin,(lt_mem_nhds hc).filter_mono nhdsWithin_le_nhds]
    with η hη hη₀
  have hη₁ : η < 1 := lt_of_lt_of_le hη hc₁
  have hp := mul_lt_mul_of_pos_left ((lt_div_iff₀ h₂).mp (show η < c from hη))
    (show 0 < η from hη₀)
  have hq : 0 < 1-η := sub_pos.mpr hη₁
  have hq' : 1-η < 1 := sub_lt_self _ hη₀
  have hr : (1-(1-η)) * (c₁ a/2) < fracRate a (1-η) :=
    lt_of_lt_of_le (by linarith) (sharp_rate a hq hq')
  have h := tail_of_rate_l28 ha hA hξ hγ hx hy ho hd he hst ht hb hq hq' hr z
  rw [show 1-(1-η) = η by ring] at h
  exact h

end Unified.Local16
end
end

/- Unified/Local16/MassChange.lean at 710c9d1, SHA256 61d78f9389a9944484a5fe27ba41e469fd73b44644e5e766f606eaa6ca9b0d64 -/
section
open ProbabilityTheory MeasureTheory Set Filter Topology Real Unified.Stable Unified.Stable.Laplace Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ}

theorem stable_mass_change_l28 [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let L := fun t => driftCorrected a Z R (min t T)
    let K := fun t ω => (amplitudeClock a R 0 (min t T) ω).toReal
    StableMassChange D X Y T Z Q R L K := by
  intro R Z Q L K
  obtain ⟨hm,h₀,hq,hinit,hl,hpass,hp,hn,hf,hc⟩ :=
    regularized_mass_change_l28 ha hA hξ hγ hx hy ho hd he T
  obtain ⟨_,hL,hs,h₂,hz,hpred,hpath,hbr⟩ := log_bracket_l28 ha hA hξ hγ hx hy ho hd he T
  refine ⟨hm,h₀,hq,hinit,hl,?_,hpass,hp,hn,hf.mono (fun _ h => h.1),log_constants a,
    ?_,hL,hs,h₂,?_,hpred,hz,hpath,hbr,?_,?_,first_overshoot_probability_l28 ha hA hξ hγ hx hy ho hd he T⟩
  · intro s t hst ht B hb f hfm
    exact (normalized_heat_l28 ha hA hξ hγ hx hy ho hd he hst ht hb hfm).2
  · intro t ht ω
    simp [L,K,driftCorrected,min_eq_left ht]
  · exact (log_actual_l28 ha hA hξ hγ hx hy ho hd he T).mono fun _ h => ⟨h.1,h.2.2⟩
  · intro s t hst ht B hb z
    simp only [L,K,min_eq_left ht,min_eq_left (hst.trans ht)]
    exact source_tail_l28 ha hA hξ hγ hx hy ho hd he hst ht hb z
  · intro f hfm
    have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
    exact (bias_lift D hac (jumpFactor_pred_l28 ha hx hy) T hc hfm).2

end Unified.Local16
end
end

#check @Unified.Local16.stable_mass_change_l28
#print axioms Unified.Local16.stable_mass_change_l28
