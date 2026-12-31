import DotBias6.Weak07

/- Unified/Local16/LogMean.lean at 710c9d1, SHA256 9786af1fc606fd18376e82a9f974ff3998ab15c2f4efc4ee5645263916794ea1 -/
section
open MeasureTheory ProbabilityTheory Set Filter Real Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} {s t T : ℝ≥0} {B : Set Ω}

theorem log_mean_l28 [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (hst : s ≤ t) (ht : t ≤ T) (hB : MeasurableSet[F s] B) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    (∫ ω in B, log (Z t ω) ∂Q) = (∫ ω in B, log (Z s ω) ∂Q) +
      c₁ a * (∫⁻ ω in B, amplitudeClock a R s t ω ∂Q).toReal := by
  intro R Z Q
  let M := fun r ω => massDifference X Y ω r
  let H := fun r ω => ENNReal.ofReal (entropy (M r ω))
  have hp := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1
  have hu := regularized_root_l28 ha (hA.measure_lt_top (μ := volume)).ne hξ hp hγ.2 hx
  have hm : Martingale M F P :=
    mass_difference_martingale_l28 hA hx hy hu (lower_root_l28 hξ hγ hx hy ho hu)
  have hn : ∀ᵐ ω ∂P, ∀ r, 0 ≤ M r ω := by
    simpa only [ratio,div_one,M] using ratio_nonneg ho zero_lt_one
  have hf (r) : (∫⁻ ω, H r ω ∂P) < ∞ := entropy_finite_l28 ha hA hξ hp hγ.2 hx ho r
  have hl (r) (hr : r ≤ T) (hb : MeasurableSet[F r] B) :
      d * (∫ ω in B, log (Z r ω) ∂Q) = (∫⁻ ω in B, H r ω ∂P).toReal -
        (log d - 1)*(∫ ω in B, M r ω ∂P) - P.real B :=
    project_log_mean hm hn hd hr hb (hf r)
  obtain ⟨heq,hfin⟩ := entropy_balance_l28 ha hA hξ hγ hx hy ho hd he hst ht hB
  have hs : (∫⁻ ω in B, H s ω ∂P) < ∞ :=
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt (hf s)
  have h := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_add hs.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne)),ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (log_constants a).1.le,ENNReal.toReal_ofReal hd.le] at h
  apply mul_left_cancel₀ hd.ne'
  rw [mul_add,hl t ht (F.mono hst _ hB),hl s (hst.trans ht) hB,hm.setIntegral_eq hst hB]
  change (∫⁻ ω in B, H t ω ∂P).toReal = (∫⁻ ω in B, H s ω ∂P).toReal +
    c₁ a * (d * (∫⁻ ω in B, amplitudeClock a R s t ω ∂Q).toReal) at h
  rw [h]
  ring

end Unified.Local16
end
end

/- Unified/Local16/LogMoment.lean at 710c9d1, SHA256 d6a349112f43a2b27c24b39ee3ebe54514cac1c5b9123907dd84eb3f7cb51004 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology Real Unified.Stable Unified.Couple
  Unified.Tail
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} {s T : ℝ≥0}

theorem regularized_log_two_l28 [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (hs : s ≤ T) :
    MemLp (fun ω => Real.log (ratio X Y d s ω)) 2 (Bias.law P (ratio X Y d) T) := by
  have hpos := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1
  have hu := regularized_root_l28 ha (hA.measure_lt_top (μ := volume)).ne hξ hpos hγ.2 hx
  have hm := ratio_martingale_l28 hA hx hy hu (lower_root_l28 hξ hγ hx hy ho hu) d
  obtain ⟨q,hq,hqa,hprod⟩ := choose_power a hpos hγ.2
  exact bias_log_two hm (ratio_nonneg ho hd) hq hs
    (ratio_power_l28 ha hA hξ hpos hγ.2 hx ho hd hq.le hqa hprod T)

end Unified.Local16
end
end

/- Unified/Local16/LogMartingale.lean at 710c9d1, SHA256 e64390c1bb0122d0945f3ae2ae07fceb3445c0c42fe658c9f3f387498971f20e -/
section
open MeasureTheory ProbabilityTheory Set Filter Real Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P Q : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} {T : ℝ≥0}

theorem log_martingale_l28 [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let L := driftCorrected a Z R
    IsProbabilityMeasure Q ∧ Martingale (fun t => L (min t T)) F Q ∧
      (∀ᵐ ω ∂Q, L 0 ω = 0) ∧
      (∀ t ≤ T, Integrable (fun ω => (amplitudeClock a R 0 t ω).toReal) Q) ∧
      ∀ t ≤ T, MemLp (fun ω => log (Z t ω)) 2 Q := by
  intro R Z Q L
  have hp := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1
  have hu := regularized_root_l28 ha (hA.measure_lt_top (μ := volume)).ne hξ hp hγ.2 hx
  have hv := lower_root_l28 hξ hγ hx hy ho hu
  have hm : Martingale Z F P := ratio_martingale_l28 hA hx hy hu hv d
  have hq : IsProbabilityMeasure Q := (mass_bias_l28 hA hx hy hu hv ho hd he T).1
  have hlog (r) (hr : r ≤ T) : MemLp (fun ω => log (Z r ω)) 2 Q :=
    regularized_log_two_l28 ha hA hξ hγ hx hy ho hd hr
  let K := fun r => amplitudeClock a R 0 r
  have hk : Adapted F K := clock_adapted (relative_driver_pred_l28 ha hx hy) a
  have hme (r) : Measurable (K r) := (hk r).mono (F.le r) le_rfl
  have hfin (r) (hr : r ≤ T) : (∫⁻ ω, K r ω ∂Q) < ∞ := by
    simpa only [Measure.restrict_univ] using (entropy_balance_l28 ha hA hξ hγ hx hy ho hd he
      (show 0 ≤ r from bot_le) hr MeasurableSet.univ).2
  have hint (r) (hr : r ≤ T) : Integrable (fun ω => (K r ω).toReal) Q :=
    integrable_toReal_of_lintegral_ne_top (hme r).aemeasurable (hfin r hr).ne
  refine ⟨hq,?_,?_,hint,hlog⟩
  · have had : Adapted F L := fun t =>
      (hm.1 t).measurable.log.sub (measurable_const.mul (hk t).ennreal_toReal)
    have hil (r) (hr : r ≤ T) : Integrable (fun ω => log (Z r ω)) Q :=
      (hlog r hr).integrable (by norm_num)
    have hid (r) (hr : r ≤ T) := (hint r hr).const_mul (c₁ a)
    refine horizon_martingale had (fun r hr => (hil r hr).sub (hid r hr)) ?_
    intro s t hst ht B hB
    have hs := hst.trans ht
    have hmean := log_mean_l28 ha hA hξ hγ hx hy ho hd he hst ht hB
    have hz (r) (hr : r ≤ T) : (∫ ω in B, L r ω ∂Q) =
        (∫ ω in B, log (Z r ω) ∂Q) - c₁ a * (∫⁻ ω in B, K r ω ∂Q).toReal := by
      change (∫ ω in B, log (Z r ω) - c₁ a * (K r ω).toReal ∂Q) = _
      rw [integral_sub (hil r hr).integrableOn (hid r hr).integrableOn,integral_const_mul,
        integral_toReal (hme r).aemeasurable (ae_restrict_of_ae (ae_lt_top (hme r) (hfin r hr).ne))]
    have hadd : (∫⁻ ω in B, K t ω ∂Q) = (∫⁻ ω in B, K s ω ∂Q) +
        ∫⁻ ω in B, amplitudeClock a R s t ω ∂Q := by
      rw [← lintegral_add_left (hme s)]
      exact lintegral_congr (clock_sum a R hst)
    have h₁ : (∫⁻ ω in B, K s ω ∂Q) < ∞ :=
      (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt (hfin s hs)
    have h₂ := (entropy_balance_l28 ha hA hξ hγ hx hy ho hd he hst ht hB).2
    rw [hz t ht,hz s hs,hadd,ENNReal.toReal_add h₁.ne h₂.ne]
    change (∫ ω in B, log (Z t ω) ∂Q) = (∫ ω in B, log (Z s ω) ∂Q) +
      c₁ a * (∫⁻ ω in B, amplitudeClock a R s t ω ∂Q).toReal at hmean
    rw [hmean]
    ring
  · have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
    filter_upwards [(ratio_initial_l28 hx hy hd he).filter_mono hac.ae_le] with ω hw
    simp [L,driftCorrected,Z,hw,amplitudeClock]

end Unified.Local16
end
end

/- Unified/Local16/FractionGenerator.lean at 710c9d1, SHA256 0d7f2b2d28daf5c0d453ffb3fc18121e02dfcec63b488733b287128e1bf6ce9d -/
section
open ProbabilityTheory MeasureTheory Set Filter Topology Real Unified.Stable Unified.Stable.Laplace Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ}

theorem fraction_generator_l28 [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    {s t : ℝ≥0} {B : Set Ω} {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hst : s ≤ t) (hB : MeasurableSet[F s] B) :
    let f := powerRate a (positiveGap A ξ γ u v)
    let M := fun r ω => massDifference X Y ω r
    ENNReal.ofReal (fracNorm q) * (∫⁻ ω in B, ENNReal.ofReal ((M s ω)^q) ∂P) =
      ENNReal.ofReal (fracNorm q) * (∫⁻ ω in B, ENNReal.ofReal ((M t ω)^q) ∂P) +
      ∫⁻ r in Ioc s t, ∫⁻ ω in B, fracPrice a q (leftGap X Y (r,ω)) *
        ENNReal.ofReal (f (r,ω)).toReal ∂P ∂timeMeasure := by
  intro f M
  have hp := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1
  have hu := regularized_root_l28 ha (hA.measure_lt_top (μ := volume)).ne hξ hp hγ.2 hx
  have hm : Martingale M F P :=
    mass_difference_martingale_l28 hA hx hy hu (lower_root_l28 hξ hγ hx hy ho hu)
  have hn : ∀ᵐ ω ∂P, ∀ r, 0 ≤ M r ω := by
    simpa only [ratio,div_one,M] using ratio_nonneg ho zero_lt_one
  have hme (r) := (hm.1 r).measurable.mono (F.le r) le_rfl
  have hl : Measurable (leftGap X Y) :=
    ((upperLeft_pred (Z := M) (F := F) (fun r => (hm.1 r).measurable)).mono
      (SheTheorem.predictable_le_ambient F) le_rfl).ennreal_toReal
  have hi := positive_gap_equation_l28 hA hξ hp.le hγ.2.le hx hy ho
  have hf : Measurable f :=
    (rate_predictable a hi.predictable).mono (SheTheorem.predictable_le_ambient F) le_rfl
  have hs (r) := mix_fraction hq hq' (P := P.restrict B) (hme r)
    (ae_restrict_of_ae (hn.mono fun _ h => h r))
  have hj : Measurable (fun z : ℝ × Ω => ENNReal.ofReal (1 - exp (-(z.1*M t z.2)))) := by
    have h' := hme t
    fun_prop
  have hk : Measurable (fun c => fracWt q c * ∫⁻ ω in B,
      ENNReal.ofReal (1 - exp (-(c*M t ω))) ∂P) :=
    (show Measurable (fracWt q) by unfold fracWt; fun_prop).mul hj.lintegral_prod_right'
  rw [← hs t,← hs s,← frac_source a q hl hf,← lintegral_add_left hk]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with c hc
  have hn' : ∀ᵐ ω ∂P.restrict B, 0 ≤ M s ω ∧ 0 ≤ M t ω :=
    ae_restrict_of_ae (hn.mono fun _ h => ⟨h s,h t⟩)
  have h := complement_mean (le_of_lt hc) (hme s) (hme t) hn'
    (gap_generator_l28 hA hξ hp.le hγ.2.le hx hy ho (le_of_lt hc) hst hB)
  rw [h,mul_add]
  congr 2
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (leftGap_fixed_l28 hξ hγ hx hy ho
    ((show (0:ℝ≥0) ≤ s from bot_le).trans_lt hr.1))] with ω hw
  rw [hw]
  rfl

end Unified.Local16
end
end

/- Unified/Local16/FractionBalance.lean at 710c9d1, SHA256 9da687e43bb75e8c84f463d0d78d0ea066189b15c86867b565c826fc40c10d05 -/
section
open ProbabilityTheory MeasureTheory Set Filter Topology Real Unified.Stable Unified.Stable.Laplace Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ}

theorem fraction_balance_l28 [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    {s t : ℝ≥0} {B : Set Ω} {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hst : s ≤ t) (hB : MeasurableSet[F s] B) :
    let R := relative A ξ γ X Y u v
    let W := fun r ω => ENNReal.ofReal (massDifference X Y ω r ^ q)
    (∫⁻ ω in B, W t ω ∂P) +
      (∫⁻ r in Ioc s t, ∫⁻ ω in B, W r ω * fracCost a q R (r,ω) ∂P ∂timeMeasure) ≤
        ∫⁻ ω in B, W s ω ∂P := by
  intro R W
  let M := fun r ω => massDifference X Y ω r
  let f := powerRate a (positiveGap A ξ γ u v)
  have hp := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1
  have hu := regularized_root_l28 ha (hA.measure_lt_top (μ := volume)).ne hξ hp hγ.2 hx
  have hm : Martingale M F P :=
    mass_difference_martingale_l28 hA hx hy hu (lower_root_l28 hξ hγ hx hy ho hu)
  have hl : Measurable (leftGap X Y) :=
    ((upperLeft_pred (Z := M) (F := F) (fun r => (hm.1 r).measurable)).mono
      (SheTheorem.predictable_le_ambient F) le_rfl).ennreal_toReal
  have hi := positive_gap_equation_l28 hA hξ hp.le hγ.2.le hx hy ho
  have hf : Measurable f :=
    (rate_predictable a hi.predictable).mono (SheTheorem.predictable_le_ambient F) le_rfl
  let : SigmaFinite timeMeasure := SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  have hr : Measurable (powerRate a R) := (rate_predictable a
    (relative_driver_pred_l28 ha hx hy)).mono (SheTheorem.predictable_le_ambient F) le_rfl
  let U := fun z => ENNReal.ofReal (leftGap X Y z ^ q) * fracCost a q R z
  let V := fun z => fracPrice a q (leftGap X Y z) * ENNReal.ofReal (f z).toReal
  have hU : Measurable U :=
    (hl.pow_const q).ennreal_ofReal.mul (measurable_const.mul hr)
  have hV : Measurable V :=
    ((fracPrice_meas a q).comp hl).mul hf.ennreal_toReal.ennreal_ofReal
  have hswap {K : ℝ≥0 × Ω → ℝ≥0∞} (hk : Measurable K) :
      (∫⁻ r in Ioc s t, ∫⁻ ω in B, K (r,ω) ∂P ∂timeMeasure) =
      ∫⁻ ω in B, ∫⁻ r in Ioc s t, K (r,ω) ∂timeMeasure ∂P :=
    lintegral_lintegral_swap (f := fun r ω => K (r,ω)) hk.aemeasurable
  have hW : (∫⁻ r in Ioc s t, ∫⁻ ω in B, W r ω * fracCost a q R (r,ω) ∂P ∂timeMeasure) =
      ∫⁻ r in Ioc s t, ∫⁻ ω in B, U (r,ω) ∂P ∂timeMeasure := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r h
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (leftGap_fixed_l28 hξ hγ hx hy ho
      ((show (0:ℝ≥0) ≤ s from bot_le).trans_lt h.1))] with ω hw
    unfold U
    rw [hw]
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (fracNorm_pos hq hq')).ne'
    ENNReal.ofReal_ne_top).mp
  rw [hW, mul_add]
  refine le_trans ?_ (fraction_generator_l28 ha hA hξ hγ hx hy ho hq hq' hst hB).symm.le
  refine add_le_add le_rfl ?_
  rw [hswap hU,hswap hV,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (hi.localCost t)] with ω hb
  have hfin : (∫⁻ r in Ioc s t, f (r,ω) ∂timeMeasure) < ∞ := by
    refine (lintegral_mono_set (Ioc_subset_Ioc_left (show 0 ≤ s from bot_le))).trans_lt ?_
    change amplitudeClock a (positiveGap A ξ γ u v) 0 t ω < ∞
    rw [← recover_clock a hi.predictable]
    exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr (BridgeScale.C_pos a).ne').lt_top hb
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  have hf' : Measurable (fun r => f (r,ω)) := hf.comp measurable_prodMk_right
  filter_upwards [ae_lt_top hf' hfin.ne] with r h
  unfold U fracCost
  rw [mul_left_comm (ENNReal.ofReal (_ ^ q)) (ENNReal.ofReal (fracRate a q))]
  exact frac_rate_eq a hq hq' (r,ω) h

end Unified.Local16
end
end
