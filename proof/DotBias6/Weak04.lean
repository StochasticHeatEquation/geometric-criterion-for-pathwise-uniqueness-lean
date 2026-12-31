import DotBias6.Weak03

/- Unified/Local16/HeatMean.lean at 710c9d1, SHA256 895e25836b40ce9da2c350750117cba1bbed10b3455f8ffb3b0e5c771ed520f1 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
  Unified.Stable Unified.Couple Unified.Mild Unified.Gaussian
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ : ℝ} {s T : ℝ≥0} {f : ℝ →ᵇ ℝ}
  [F.IsComplete P] [F.IsRightContinuous]

theorem heat_mean_l28 (ha : MeasurableSet A) (hξ : 0 < ξ) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hu : RootBound a P A ξ γ u)
    (hst : s < T) (hf : Integrable f) {B : Set Ω} (hB : MeasurableSet[F s] B) :
    Integrable (fun ω => pair (X T ω) f) P ∧
    Integrable (fun ω => pair (X s ω) (heat f ((T:ℝ)-s))) P ∧
    (∫ ω in B, pair (X T ω) f ∂P) = ∫ ω in B, pair (X s ω) (heat f ((T:ℝ)-s)) ∂P := by
  have hb := Lip.shifted_coeff ha hξ hγ hg
  obtain ⟨J,op,hJ⟩ := hx.operator hb.meas hb.nonneg T
  obtain ⟨I,hi,hI⟩ := hJ _ (backward_good T T f)
  obtain ⟨K,hk,hK⟩ := hJ _ (backward_good s T f)
  have hstop := backward_restrict hst.le hi hk
  have hm : Martingale I F P := by
    let H := fun (w : Ω) t y => shifted A ξ γ y (u t w y)
    have he : timeMarkField 1 (amp (shifted A ξ γ) u) (backward T T f) =
        driver (fun w r y => backward T T f (r,y) * H w r y) := by
      funext z
      simp only [timeMarkField,amp,Real.rpow_one,Real.coe_toNNReal _ (hb.nonneg _ _),driver,H]
    rw [he] at hi
    exact root_martingale hi (weighted_root hu (backward_bound T T f))
  let c := pair μ (heat f T)
  have ht : (fun ω => pair (X T ω) f) =ᵐ[P] (fun ω => c + I T ω) := by
    filter_upwards [op.terminal hx.paths.cadlag hx.paths.initial f hf,hI] with ω hw hw'
    exact hw.trans (congrArg (c + ·) hw')
  have hs : (fun ω => pair (X s ω) (heat f ((T:ℝ)-s))) =ᵐ[P] (fun ω => c + I s ω) := by
    filter_upwards [(op.restrict hst.le).smoothed_average hx.paths.cadlag hx.paths.initial
      (NNReal.coe_lt_coe.mpr hst) f hf,hK,hstop] with ω hw hw' hw''
    exact hw.trans (congrArg (c + ·) (hw'.trans hw''))
  have h := (martingale_const F P c).add hm
  refine ⟨(h.integrable T).congr ht.symm,(h.integrable s).congr hs.symm,?_⟩
  exact (integral_congr_ae (ae_restrict_of_ae ht)).trans ((h.setIntegral_eq hst.le hB).symm.trans
    (integral_congr_ae (ae_restrict_of_ae hs.symm)))

end Unified.Local16
end
end

/- Unified/Local16/HeatBorel.lean at 710c9d1, SHA256 49e376aa4c51bdb5dc04737384b27c9c7d62b00699e66c7d7e64786dd8d9237f -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
  Unified.Stable Unified.Couple Unified.Mild Unified.Gaussian
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ : ℝ} {s T : ℝ≥0}
  [F.IsComplete P] [F.IsRightContinuous]

set_option maxHeartbeats 600000 in
theorem heat_measure_l28 (ha : MeasurableSet A) (hA : Bornology.IsBounded A)
    (hξ : 0 < ξ) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hu : RootBound a P A ξ γ u)
    (hst : s < T) {B : Set Ω} (hB : MeasurableSet[F s] B) :
    meanMeasure (P.restrict B) (X T) =
      diffuse ((T:ℝ)-s) (meanMeasure (P.restrict B) (X s)) := by
  let t := (T:ℝ)-s
  have hme (r) : Measurable (X r) := (hx.paths.adapted r).mono (F.le r) le_rfl
  have hfin (r) : IsFiniteMeasure (meanMeasure (P.restrict B) (X r)) :=
    mean_finite (hme r) ((mass_martingale_l28 hA hx hu).integrable r).integrableOn
  let ρ := meanMeasure (P.restrict B) (X s)
  have : IsFiniteMeasure ρ := hfin s
  have : IsFiniteMeasure (meanMeasure (P.restrict B) (X T)) := hfin T
  have he : meanMeasure (P.restrict B) (X T) = diffuse t ρ := by
    apply Measure.ext_of_integral_eq_on_compactlySupported_nnreal
    intro g
    let k := g.toReal.toBoundedContinuousFunction
    have hn (x) : 0 ≤ k x := g.toReal_nonneg x
    have hi : Integrable k := g.toReal.integrable
    obtain ⟨ht,hs,he⟩ := heat_mean_l28 ha hξ hγ hg hx hu hst hi hB
    have hm := heat_measurable k t
    have hp (y) : 0 ≤ heat k t y := integral_nonneg (fun _ => hn _)
    simp_rw [← CompactlySupportedContinuousMap.toReal_apply g]
    change (∫ y, k y ∂meanMeasure (P.restrict B) (X T)) = ∫ y, k y ∂diffuse t ρ
    rw [diffuse_integral]
    exact (mean_integral (hme T) k.continuous.measurable hn k.norm_coe_le_norm
      ht.integrableOn).trans (he.trans (mean_integral (hme s) hm hp (heat_bound k t)
        hs.integrableOn).symm)
  exact he

end Unified.Local16
end
end

/- Unified/Local16/GapHeat.lean at 710c9d1, SHA256 2ec76ef68492f8d3a62e04592ced43de82a3d168ea99f4d2e24449f54795f8d9 -/
section
open MeasureTheory ProbabilityTheory Set Filter Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ : ℝ} {s T : ℝ≥0}
  [F.IsComplete P] [F.IsRightContinuous]

theorem gap_heat_mean_l28 (ha : MeasurableSet A) (hA : Bornology.IsBounded A)
    (hξ : 0 < ξ) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (hu : RootBound a P A ξ γ u) (hv : RootBound a P A ξ γ v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hst : s < T) {B : Set Ω} (hB : MeasurableSet[F s] B)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω in B, ∫⁻ y, f y ∂(gapState X Y T ω : Measure ℝ) ∂P) =
      ∫⁻ ω in B, ∫⁻ y, heatBorel ((T:ℝ)-s) f y ∂(gapState X Y s ω : Measure ℝ) ∂P := by
  let L := P.restrict B
  let G := gapState X Y
  have mx (r) : Measurable (X r) := (hx.paths.adapted r).mono (F.le r) le_rfl
  have my (r) : Measurable (Y r) := (hy.paths.adapted r).mono (F.le r) le_rfl
  have mw (r) : Measurable (G r) :=
    (gap_adapted hx.paths.adapted hy.paths.adapted ho r).mono (F.le r) le_rfl
  have eq (r) : meanMeasure L (X r) = meanMeasure L (G r) + meanMeasure L (Y r) :=
    mean_add_gap (mx r) (my r) (mw r)
      (ae_restrict_of_ae (ho.mono fun _ h => (Measure.sub_add_cancel_of_le (h r)).symm))
  have fy (r) : IsFiniteMeasure (meanMeasure L (Y r)) :=
    mean_finite (my r) ((mass_martingale_l28 hA hy hv).integrable r).integrableOn
  have fx : IsFiniteMeasure (meanMeasure L (X s)) :=
    mean_finite (mx s) ((mass_martingale_l28 hA hx hu).integrable s).integrableOn
  have : IsFiniteMeasure (meanMeasure L (G s)) := isFiniteMeasure_of_le (meanMeasure L (X s)) (by
    rw [eq s]
    exact Measure.le_add_right le_rfl)
  have hfs := fy s
  have hfT := fy T
  have he := heat_measure_l28 ha hA hξ hγ hg hx hu hst hB
  have he' : meanMeasure L (Y T) = diffuse ((T:ℝ)-s) (meanMeasure L (Y s)) :=
    heat_measure_l28 ha hA hξ hγ hg hy hv hst hB
  rw [eq T,eq s,diffuse_add,← he'] at he
  have hk := congrArg (fun ρ => ρ - meanMeasure L (Y T)) he
  simp only [Measure.add_sub_cancel] at hk
  rw [← mean_lintegral (mw T) hf,hk,diffuse_lintegral _ _ hf]
  exact mean_lintegral (mw s) (heatBorel_meas _ hf)

end Unified.Local16
end
end

/- Unified/Local16/Normalized.lean at 710c9d1, SHA256 a5d8ff70d48ff3395cd596821deaee6cf0a9854e7781de12d1cf1520fe661ced -/
section
open MeasureTheory ProbabilityTheory Set Filter Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} {s t T : ℝ≥0} {f : ℝ → ℝ≥0∞}

theorem normalized_heat_l28 [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A)
    (hξ : 0 < ξ) (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (hst : s < t) (ht : t ≤ T) {B : Set Ω} (hB : MeasurableSet[F s] B)
    (hf : Measurable f) :
    let Q := Bias.law P (ratio X Y d) T
    IsProbabilityMeasure Q ∧
      (∫⁻ ω in B, normalized X Y t f ω ∂Q) =
        ∫⁻ ω in B, normalized X Y s (heatBorel ((t:ℝ)-s) f) ω ∂Q := by
  intro Q
  have hpos := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1
  have hu := regularized_root_l28 ha (hA.measure_lt_top (μ := volume)).ne hξ hpos hγ.2 hx
  have hv := lower_root_l28 hξ hγ hx hy ho hu
  have hm := ratio_martingale_l28 hA hx hy hu hv d
  refine ⟨(mass_bias_l28 hA hx hy hu hv ho hd he T).1,?_⟩
  unfold Q
  rw [project_normalized hx.paths.adapted hy.paths.adapted ho hd hm ht (F.mono hst.le _ hB) hf,
    project_normalized hx.paths.adapted hy.paths.adapted ho hd hm (hst.le.trans ht) hB
      (heatBorel_meas _ hf),
    gap_heat_mean_l28 ha hA hξ hpos.le hγ.2.le hx hy hu hv ho hst hB hf]

end Unified.Local16
end
end

/- Unified/Local16/Threshold.lean at 710c9d1, SHA256 a9ce77630d6d6ef860764adbcae4185c75095f73a4dd81667dd7a88bedba5e2e -/
section
open MeasureTheory Set Filter Real Unified.Stable Unified.Stable.Laplace Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d w : ℝ}

variable {B : ℝ≥0 × Ω → ℝ}

theorem jumpTest_pred_l28 (ha : MeasurableSet A) (hx : L28Jump D (shifted A ξ γ) μ X u)
    (hy : L28Jump D (shifted A ξ γ) ν Y v) (hB : Measurable[F.predictable] B) (w : ℝ) :
    MarkedPredictable F (jumpTest (relative A ξ γ X Y u v) B w) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hb : Measurable (fun z : (ℝ≥0 × Ω) × ℝ × ℝ => B z.1) := hB.comp measurable_fst
  have hr := (relative_pred_l28 ha hx hy).comp
    (measurable_fst.prodMk (measurable_snd.fst :
      Measurable (fun z : (ℝ≥0 × Ω) × ℝ × ℝ => z.2.1)))
  exact Measurable.ite ((measurableSet_lt (measurable_const (a := (0:ℝ))) hb).inter
    (measurableSet_lt (hb.add (measurable_const (a := w)))
      ((measurable_const (a := (1:ℝ))).add (hr.mul measurable_snd.snd)).log)) measurable_const measurable_const

theorem threshold_count_l28 [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (hu : RootBound a P A ξ γ u)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (hB : Measurable[F.predictable] B) (hw : 0 ≤ w) (T : ℝ≥0) :
    let R := relative A ξ γ X Y u v
    let Q := Bias.law P (ratio X Y d) T
    (∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (jumpTest R B w (ω,p)) ∂D.N ω ∂Q) ≤
      ENNReal.ofReal (exp (-(a.val-1)*w)) *
        ∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (jumpTest R B 0 (ω,p)) ∂D.N ω ∂Q := by
  intro R Q
  have hc (c : ℝ) := mass_compensator_l28 ha hA hξ hγ hx hy hu ho hd he T
    (jumpTest_pred_l28 ha hx hy hB c) (fun z => by unfold jumpTest exceed; split <;> simp)
  let f := fun c (z : Ω × Point) => ENNReal.ofReal
    (jumpFactor A ξ γ X Y u v z * jumpTest R B c z)
  have hm (c : ℝ) (ω : Ω) : Measurable (fun p => f c (ω,p)) :=
    ((jumpFactor_pred_l28 ha hx hy).measurable.mul
      (jumpTest_pred_l28 ha hx hy hB c).measurable).ennreal_ofReal.comp measurable_prodMk_left
  erw [hc w,hc 0,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  change (∫⁻ p in before T, f w (ω,p) ∂intensity a) ≤
    ENNReal.ofReal (exp (-(a.val-1)*w)) * ∫⁻ p in before T, f 0 (ω,p) ∂intensity a
  let : SigmaFinite timeMeasure := SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  rw [Control.before_intensity,lintegral_prod _ (hm w ω).aemeasurable,
    lintegral_prod _ (hm 0 ω).aemeasurable,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun s => ?_
  erw [lintegral_prod _ ((hm w ω).comp measurable_prodMk_left).aemeasurable,
    lintegral_prod _ ((hm 0 ω).comp measurable_prodMk_left).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun y => exceed_rate a (B (s,ω)) (r := R ω s y) hw (relative_nonneg ω s y)

end Unified.Local16
end
end

/- Unified/Local16/CrossProbability.lean at 710c9d1, SHA256 75ad0f0265a1af35aa269c9b4080f0d3887288a7cb39346e4f4d800226e3e7ff -/
section
open MeasureTheory Set Filter Topology Real Unified.Stable Unified.Stable.Laplace Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P Q : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d w : ℝ}

variable [F.IsComplete P] [F.IsRightContinuous]

theorem gapCross_probability_l28
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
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
  have hv := lower_root_l28 hξ hγ hx hy ho hu
  have hm := ratio_martingale_l28 hA hx hy hu hv d
  have hB := barrier_pred (Z := Z) (F := F) (fun t => (hm.1 t).measurable) b
  have hi := relative_under_bias_l28 hA hξ hγ hx hy hu ho hd he T
  have hl : ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, 0 < t → t ≤ T → 0 < Function.leftLim (fun s => Z s ω) t := by
    filter_upwards [(mass_bias_l28 hA hx hy hu hv ho hd he T).2.1,
      (ratio_paths_l28 hx hy 1).filter_mono hac.ae_le] with ω hp hc t ht hT
    obtain ⟨r,hr,hr'⟩ := hp
    have hk : IsCadlag (massDifference X Y ω) := by simpa only [ratio,div_one] using hc
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
    rw [leftLim_eq_of_tendsto (f := fun s => Z s ω) ((hk.tendsto_nhdsLT_leftLim t).div_const d)]
    exact div_pos (hr.trans_le (hr' _ hT).2) hd
  have h (c : ℝ) (hc : 0 ≤ c) :
      (∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (jumpTest R (barrier Z b) c (ω,p)) ∂D.N ω ∂Q) =
        Q (gapCross D Z T b c) := by
    have hk := jumpTest_pred_l28 ha hx hy hB c
    have hu' (z) : jumpTest R (barrier Z b) c z = 0 ∨ jumpTest R (barrier Z b) c z = 1 := by
      unfold jumpTest exceed
      split <;> simp
    refine (lintegral_congr (picked_eq D hk hu' T)).trans ?_
    exact measured_indicator (picked_meas D hk hac T)
      (picked_cross D hac ((ratio_paths_l28 hx hy d).filter_mono hac.ae_le)
        hl relative_nonneg (hi.mono fun _ h => h.2) b hc)
  rw [← h w hw,← h 0 le_rfl]
  exact threshold_count_l28 ha hA hξ hγ hx hy hu ho hd he hB hw T

end Unified.Local16
end
end

/- Unified/Local16/Passage.lean at 710c9d1, SHA256 99eceea4446652642f43c020117100db9e28e3612894e284ee3f33e3590df236 -/
section
open MeasureTheory Set Filter Topology Real Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} [F.IsComplete P] [F.IsRightContinuous]

theorem first_overshoot_probability_l28
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    ∀ᵐ b : ℝ ∂volume, 0 < b → ∀ w : ℝ, 0 ≤ w →
      Q (firstOvershoot Z T b w) ≤ ENNReal.ofReal (exp (-(a.val-1)*w)) * Q (logHit Z T b) := by
  intro Z Q
  have hu := regularized_root_l28 ha (hA.measure_lt_top (μ := volume)).ne hξ
    ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1) hγ.2 hx
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hv := lower_root_l28 hξ hγ hx hy ho hu
  have hm := ratio_martingale_l28 hA hx hy hu hv d
  have had : Adapted F Z := fun t => (hm.1 t).measurable
  filter_upwards [typical_levels D had (ratio_paths_l28 hx hy d) hac] with b hl hb w hw
  refine le_trans ?_ ((gapCross_probability_l28 ha hA hξ hγ hx hy hu ho hd he b hw T).trans
    (mul_le_mul_right (measure_mono ?_) _))
  · apply measure_mono_ae
    filter_upwards [hl,(mass_bias_l28 hA hx hy hu hv ho hd he T).2.1,
      (ratio_initial_l28 hx hy hd he).filter_mono hac.ae_le,
      (ratio_paths_l28 hx hy d).filter_mono hac.ae_le,
      (ratio_paths_l28 hx hy 1).filter_mono hac.ae_le,
      (ordered_mass_jumps_l28 hξ hγ hx hy ho).filter_mono hac.ae_le] with ω havoid hp h₀ hc hc' hj hω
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

end Unified.Local16
end
end
