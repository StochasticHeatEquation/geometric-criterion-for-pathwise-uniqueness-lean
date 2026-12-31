import DotBias6.Weak05

/- Unified/Local16/PositiveGap.lean at 710c9d1, SHA256 6b62ee635c22ddb30315b72a5bda6d69d130da717b5fde26bc1070a829b0e42b -/
section
open MeasureTheory ProbabilityTheory Set Filter Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ : ℝ}

theorem positive_gap_equation_l28 [F.IsComplete P] [F.IsRightContinuous]
    (hA : Bornology.IsBounded A) (hξ : 0 < ξ) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ)) :
    Compensated D (driver (positiveGap A ξ γ u v)) (gapNoise X Y μ ν) := by
  have hi := gap_equation_l28 hA hx hy
  have ha := observed_pred hx.paths.predictable
  have hb := observed_pred hy.paths.predictable
  have hm := measurableSet_le hb.measurable ha.measurable
  have he : ∀ᵐ z ∂P.prod (intensity a), observed v z ≤ observed u z := by
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    filter_upwards [current_order_l28 hx.paths hy.paths ho] with ω hw
    apply (Measure.ae_prod_iff_ae_ae (measurable_prodMk_left hm)).mpr
    filter_upwards [nnreal_time (R := fun s => ∀ᵐ y ∂volume, v s ω y ≤ u s ω y) hw] with s hs
    exact Measure.quasiMeasurePreserving_fst.ae (hs.mono fun _ h => NNReal.coe_le_coe.mpr h)
  apply hi.congr_field
  · have eq : driver (positiveGap A ξ γ u v) = fun z => max (gapMark A ξ γ u v z) 0 := by
      funext z
      simp only [driver,positiveGap,max_mul_of_nonneg _ _ (le_max_right _ (0:ℝ)),zero_mul,gapMark]
    rw [eq]
    exact Measurable.max hi.predictable measurable_const
  · filter_upwards [he] with z hz
    have hn : 0 ≤ regularGap A ξ γ u v z.1 z.2.1 z.2.2.1 :=
      (shifted_increment A z.2.2.1 hξ hγ hg hz).1
    simp only [driver,positiveGap,max_eq_left hn,gapMark]

end Unified.Local16
end
end

/- Unified/Local16/GapLaplace.lean at 710c9d1, SHA256 07c06bcbc2e74bf54284c24845a95ea38644a2b0f59c596ecbc5b8cb513939e8 -/
section
open MeasureTheory ProbabilityTheory Set Filter Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ c : ℝ}

theorem gap_laplace_l28 [F.IsComplete P] [F.IsRightContinuous]
    (hA : Bornology.IsBounded A) (hξ : 0 < ξ) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ)) (hc : 0 ≤ c) :
    let Z := gapTransform a (positiveGap A ξ γ u v) (gapNoise X Y μ ν) c
    Martingale Z F P ∧
    (∀ᵐ ω ∂P, ∀ t, 0 < Z t ω ∧ Z t ω ≤ Real.exp (c * ((μ.mass : ℝ) - (ν.mass : ℝ)))) ∧
    ∀ t (B : Set Ω), MeasurableSet[F 0] B → (∫ ω in B, Z t ω ∂P) = P.real B := by
  intro Z
  let H := positiveGap A ξ γ u v
  let I := gapNoise X Y μ ν
  let d := (μ.mass : ℝ) - (ν.mass : ℝ)
  have hi : Compensated D (driver H) I := positive_gap_equation_l28 hA hξ hγ hg hx hy ho
  have hh (ω s y) : 0 ≤ H ω s y := le_max_right ..
  have hn (z) : 0 ≤ c * driver H z := mul_nonneg hc (mul_nonneg (hh _ _ _) (le_max_right ..))
  have hb : ∀ᵐ ω ∂P, ∀ t, -(c * I t ω) ≤ c*d := by
    filter_upwards [ratio_nonneg ho zero_lt_one] with ω hw t
    have h : 0 ≤ massDifference X Y ω t := by simpa only [ratio,div_one] using hw t
    change -(c * (massDifference X Y ω t - d)) ≤ c*d
    rw [mul_sub,neg_sub]
    exact sub_le_self _ (mul_nonneg hc h)
  let L := Laplace.density a (fun z => c * driver H z) (fun t ω => c * I t ω)
  obtain ⟨hm,h₀⟩ := bounded_laplace (hi.mul c) hn hb
  have he (t) : L t =ᵐ[P] Z t := by
    filter_upwards [driver_area hc hh (signed_driver_section hi.predictable) (hi.mul c) t]
      with ω hw
    exact congrArg (fun r => Real.exp (-(c * I t ω) - r)) hw
  have ha (t) : Measurable[F t] (Z t) := by
    intro S hS
    apply Filtration.IsComplete.measurableSet_of_ae_eq ((hm.1 t).measurable hS) (μ := P)
    filter_upwards [he t] with ω hw
    change Z t ω ∈ S ↔ L t ω ∈ S
    rw [hw]
  refine ⟨hm.congr (fun t => (ha t).stronglyMeasurable) he,?_,?_⟩
  · filter_upwards [hb] with ω hw t
    exact ⟨Real.exp_pos _,Real.exp_le_exp.mpr ((sub_le_self _
      (mul_nonneg (Real.rpow_nonneg hc _) ENNReal.toReal_nonneg)).trans (hw t))⟩
  · intro t B hB
    exact (integral_congr_ae (ae_restrict_of_ae (he t).symm)).trans (h₀ t B hB)

end Unified.Local16
end
end

/- Unified/Local16/Generator.lean at 710c9d1, SHA256 1369e129cd0dd0e0dd21aa09fbffc427d31c3cbe3adc89d8289997d3c5dfe7e0 -/
section
open MeasureTheory ProbabilityTheory Set Filter Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ c : ℝ} {s t : ℝ≥0} {B : Set Ω}

theorem gap_generator_l28 [F.IsComplete P] [F.IsRightContinuous]
    (hA : Bornology.IsBounded A) (hξ : 0 < ξ) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ)) (hc : 0 ≤ c)
    (hst : s ≤ t) (hB : MeasurableSet[F s] B) :
    let f := powerRate a (positiveGap A ξ γ u v)
    let U := gapTest X Y c
    (∫⁻ ω in B, U t ω ∂P) = (∫⁻ ω in B, U s ω ∂P) +
      ∫⁻ r in Ioc s t, ∫⁻ ω in B, U r ω * ENNReal.ofReal (c^a.val * (f (r,ω)).toReal)
        ∂P ∂timeMeasure := by
  intro f U
  let H := positiveGap A ξ γ u v
  let I := gapNoise X Y μ ν
  let Z := gapTransform a H I c
  let d := (μ.mass : ℝ) - (ν.mass : ℝ)
  let k := ENNReal.ofReal (Real.exp (-(c*d)))
  have hi := positive_gap_equation_l28 hA hξ hγ hg hx hy ho
  obtain ⟨hm,hn,_⟩ := gap_laplace_l28 hA hξ hγ hg hx hy ho hc
  have hz : ∀ᵐ ω ∂P, Z 0 ω = 1 := by
    filter_upwards [hx.paths.initial,hy.paths.initial] with ω h k
    simp [Z,gapTransform,I,gapNoise,massDifference,amplitudeClock,h,k]
  have hfin : ∀ᵐ ω ∂P, cum (fun r => f (r,ω)) t < ∞ := by
    filter_upwards [hi.localCost t] with ω hw
    change amplitudeClock a H 0 t ω < ∞
    rw [← recover_clock a hi.predictable]
    exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr (BridgeScale.C_pos a).ne').lt_top hw
  have hf : Measurable[F.predictable] f := rate_predictable a hi.predictable
  let V := fun r ω => ENNReal.ofReal (Z r ω) * clockE f (c^a.val) (r,ω)
  have he : (∫⁻ ω in B, V t ω ∂P) = (∫⁻ ω in B, V s ω ∂P) +
      ∫⁻ r in Ioc s t, ∫⁻ ω in B, V r ω * ENNReal.ofReal (c^a.val * (f (r,ω)).toReal)
        ∂P ∂timeMeasure :=
    unwind hm (hn.mono fun _ h r => (h r).1.le) hz hst hB hf (Real.rpow_nonneg hc _) hfin
  have hk : k ≠ ∞ := ENNReal.ofReal_ne_top
  have hv (r ω) : k * V r ω = U r ω := by
    change ENNReal.ofReal (Real.exp (-(c*d))) *
      (ENNReal.ofReal (Real.exp (-(c * (massDifference X Y ω r - d)) -
        c ^ a.val * (amplitudeClock a H 0 r ω).toReal)) *
       ENNReal.ofReal (Real.exp (c ^ a.val * (amplitudeClock a H 0 r ω).toReal))) = _
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add,← Real.exp_add]
    unfold U gapTest
    congr 2
    ring
  have h := congrArg (k * ·) he
  simp only [mul_add,← lintegral_const_mul' _ _ hk,← mul_assoc,hv] at h
  exact h

end Unified.Local16
end
end

/- Unified/Local16/EntropyGenerator.lean at 710c9d1, SHA256 d9004834e1f7d1dce9ccb60a0b06d31e03fd5abaae99db804d0596c3b85aa6cd -/
section
open MeasureTheory ProbabilityTheory Set Filter Real Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ : ℝ} {s t : ℝ≥0} {B : Set Ω}

theorem leftGap_fixed_l28 [F.IsComplete P] (hξ : 0 < ξ) (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (ht : 0 < t) :
    ∀ᵐ ω ∂P, leftGap X Y (t,ω) = massDifference X Y ω t := by
  filter_upwards [ratio_paths_l28 hx hy 1,ratio_fixed_l28 hξ hγ hx hy ho 1 t ht,ratio_nonneg ho zero_lt_one]
    with ω hc he hn
  simp only [ratio,div_one] at hc he hn
  rw [leftGap,upperLeft_eq hc ht,he,ENNReal.toReal_ofReal (hn t)]

theorem entropy_generator_l28 [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hst : s ≤ t) (hB : MeasurableSet[F s] B) :
    let f := powerRate a (positiveGap A ξ γ u v)
    let M := fun r ω => massDifference X Y ω r
    (∫⁻ ω in B, ENNReal.ofReal (entropy (M t ω)) ∂P) =
      (∫⁻ ω in B, ENNReal.ofReal (entropy (M s ω)) ∂P) +
      ∫⁻ r in Ioc s t, ∫⁻ ω in B, entropyPrice a (leftGap X Y (r,ω)) *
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
  have hf : Measurable f :=
    (rate_predictable a (positive_gap_equation_l28 hA hξ hp.le hγ.2.le hx hy ho).predictable).mono
      (SheTheorem.predictable_le_ambient F) le_rfl
  have hs (r) := mix_entropy (P := P.restrict B) (hme r)
    (ae_restrict_of_ae (hn.mono fun _ h => h r))
  have hj : Measurable (fun z : ℝ × Ω => ENNReal.ofReal (remainderTest (M s z.2) z.1)) := by
    have h' := hme s
    unfold remainderTest
    fun_prop
  have hk : Measurable (fun c => wt c * ∫⁻ ω in B, ENNReal.ofReal (remainderTest (M s ω) c) ∂P) :=
    (show Measurable wt by unfold wt; fun_prop).mul hj.lintegral_prod_right'
  rw [← hs t,← hs s,← mix_price a hl hf,← lintegral_add_left hk]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with c hc
  have h := center_generator hm hn (le_of_lt hc) hst hB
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

/- Unified/Local16/ClockProject.lean at 710c9d1, SHA256 9f49ec0d6ae1b081149eae2072bb239ec2e997cb1aad0477a56d4b53989d7047 -/
section
open MeasureTheory ProbabilityTheory Set Filter Real Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} {s t T : ℝ≥0} {B : Set Ω}

theorem project_relative_l28 [F.IsComplete P]
    (ha : MeasurableSet A) (hξ : 0 < ξ) (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (hm : Martingale (ratio X Y d) F P) (ht : t ≤ T) (hB : MeasurableSet[F s] B) :
    let R := relative A ξ γ X Y u v
    let Q := Bias.law P (ratio X Y d) T
    (∫⁻ ω in B, ∫⁻ r in Ioc s t, ENNReal.ofReal (leftGap X Y (r,ω)) *
      powerRate a R (r,ω) ∂timeMeasure ∂P) =
        ENNReal.ofReal d * ∫⁻ ω in B, amplitudeClock a R s t ω ∂Q := by
  intro R Q
  let : SigmaFinite timeMeasure := SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  have hn := ratio_nonneg ho hd
  have hq : IsProbabilityMeasure Q := Bias.probability hm hn (ratio_initial_l28 hx hy hd he) T
  have hM : Adapted F (fun r ω => massDifference X Y ω r) :=
    fun r => (Clock.measurable_mass.comp (hx.paths.adapted r)).sub
      (Clock.measurable_mass.comp (hy.paths.adapted r))
  have hl : Measurable (leftGap X Y) :=
    ((upperLeft_pred hM).mono (SheTheorem.predictable_le_ambient F) le_rfl).ennreal_toReal
  have hf : Measurable[F.predictable] (powerRate a R) :=
    rate_predictable a (relative_driver_pred_l28 ha hx hy)
  have hf' : Measurable (powerRate a R) := hf.mono (SheTheorem.predictable_le_ambient F) le_rfl
  have hw := hl.ennreal_ofReal.mul hf'
  have h₁ := lintegral_lintegral_swap (μ := P.restrict B) (ν := timeMeasure.restrict (Ioc s t))
    (f := fun ω r => ENNReal.ofReal (leftGap X Y (r,ω)) * powerRate a R (r,ω))
    (hw.comp measurable_swap).aemeasurable
  have h₂ := lintegral_lintegral_swap (μ := Q.restrict B) (ν := timeMeasure.restrict (Ioc s t))
    (f := fun ω r => powerRate a R (r,ω)) (hf'.comp measurable_swap).aemeasurable
  refine h₁.trans (Eq.trans ?_ (congrArg (ENNReal.ofReal d * ·) h₂.symm))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  erw [set_project hm hn (hr.2.trans ht) (F.mono hr.1.le _ hB) (rate_past hf r).1,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (leftGap_fixed_l28 hξ hγ hx hy ho
    ((show (0:ℝ≥0) ≤ s from bot_le).trans_lt hr.1))] with ω he'
  rw [he',← mul_assoc,← ENNReal.ofReal_mul hd.le,ratio,mul_div_cancel₀ _ hd.ne']

end Unified.Local16
end
end
