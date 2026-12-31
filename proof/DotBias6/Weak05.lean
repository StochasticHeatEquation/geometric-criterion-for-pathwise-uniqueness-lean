import DotBias6.Weak04

/- Unified/Local16/LogJump.lean at 710c9d1, SHA256 05e7393b4fc7ca893007c2c20faf0a451f99abae68592c6225c304de0c2933aa -/
section
open MeasureTheory Set Filter Topology Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} [F.IsComplete P] [F.IsRightContinuous]

theorem log_mass_jumps_l28 (hA : Bornology.IsBounded A)
    (hξ : 0 < ξ) (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u)
    (hy : L28Jump D (shifted A ξ γ) ν Y v) (hu : RootBound a P A ξ γ u)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    ∀ᵐ ω ∂Bias.law P (ratio X Y d) T, let L := fun t => Real.log (ratio X Y d t ω);
      L 0 = 0 ∧
      (∀ p : Point, D.N ω {p} ≠ 0 → 0 < p.1 → p.1 ≤ T →
        L p.1 - Function.leftLim L p.1 =
          Real.log (1 + p.2.2 * relative A ξ γ X Y u v ω p.1 p.2.1)) ∧
      (∀ t : ℝ≥0, 0 < t → t ≤ T → (∀ p : Point, p.1 = t → D.N ω {p} = 0) →
        L t = Function.leftLim L t) ∧
      ∀ t : ℝ≥0, 0 < t → t ≤ T → Function.leftLim L t ≤ L t := by
  have hac : Bias.law P (ratio X Y d) T ≪ P := withDensity_absolutelyContinuous _ _
  have hv := lower_root_l28 hξ hγ hx hy ho hu
  filter_upwards [(mass_bias_l28 hA hx hy hu hv ho hd he T).2.1,
    relative_under_bias_l28 hA hξ hγ hx hy hu ho hd he T,
    (ratio_paths_l28 hx hy 1).filter_mono hac.ae_le,
    (ordered_mass_jumps_l28 hξ hγ hx hy ho).filter_mono hac.ae_le,
    (ratio_initial_l28 hx hy hd he).filter_mono hac.ae_le,
    D.all_atoms_positive.filter_mono hac.ae_le] with ω hw hj hc hm h₀ hmark
  intro L
  obtain ⟨b,hb,hl⟩ := hw
  have hk : IsCadlag (massDifference X Y ω) := by simpa only [ratio,div_one] using hc
  have hp (t) (ht : t ≤ T) := div_pos (hb.trans_le (hl t ht).2) hd
  have hl' (t) (ht : 0 < t) (hT : t ≤ T) :
      Function.leftLim L t = Real.log (Function.leftLim (massDifference X Y ω) t / d) := by
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
    exact leftLim_eq_of_tendsto (((hk.tendsto_nhdsLT_leftLim t).div_const d).log (hp t hT).ne')
  refine ⟨by simp [L,h₀],?_,?_,?_⟩
  · intro p h ht hT
    have : (𝓝[<] p.1).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
    rw [hl' _ ht hT]
    unfold L
    have hr := mul_nonneg (hmark p h).le
      (relative_nonneg (A := A) (ξ := ξ) (γ := γ) (X := X) (Y := Y) (u := u) (v := v) ω p.1 p.2.1)
    rw [hj.2 p h ht hT,leftLim_eq_of_tendsto (f := fun t => ratio X Y d t ω)
      ((hk.tendsto_nhdsLT_leftLim p.1).div_const d),
      Real.log_mul (hp p.1 hT).ne' (add_pos_of_pos_of_nonneg zero_lt_one hr).ne',add_sub_cancel_left]
  · intro t ht hT h
    rw [hl' _ ht hT,← sub_eq_zero.mp (hm.2.1 t ht h)]
    rfl
  · intro t ht hT
    rw [hl' _ ht hT]
    exact Real.log_le_log (hp t hT) (div_le_div_of_nonneg_right (hm.2.2 t ht) hd.le)

end Unified.Local16
end
end

/- Unified/Local16/LogComp.lean at 710c9d1, SHA256 8cd679d05133128a8ccc11a4f79ab18722a6abe4f0333bc68428e54deba04530 -/
section
open MeasureTheory Set Filter Unified.Stable Unified.Stable.Laplace Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} {W : ℝ≥0 × Ω → ℝ}

theorem log_square_compensation_l28 [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A)
    (hξ : 0 < ξ) (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (hw : Measurable[F.predictable] W) (T : ℝ≥0) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    AEMeasurable (testedJumps D Z W T) Q ∧
    (∫⁻ ω, testedJumps D Z W T ω ∂Q) =
      ENNReal.ofReal (c₂ a) * ∫⁻ ω, testedClock a R W T ω ∂Q := by
  intro R Z Q
  have hu := regularized_root_l28 ha (hA.measure_lt_top (μ := volume)).ne hξ
    ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1) hγ.2 hx
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  let b := jumpFactor A ξ γ X Y u v
  have hb : MarkedPredictable F b := jumpFactor_pred_l28 ha hx hy
  have hw' : MarkedPredictable F (fun z => W (z.2.1,z.1)) := hw.comp measurable_fst
  let f := fun z : (ℝ≥0 × Ω) × ℝ × ℝ =>
    ENNReal.ofReal (W z.1) * ENNReal.ofReal ((Real.log (b (z.1.2,z.1.1,z.2)))^2)
  have hf : Measurable[F.predictable.prod inferInstance] f :=
    (hw.comp measurable_fst).ennreal_ofReal.mul ((Measurable.log hb).pow_const 2).ennreal_ofReal
  have h := bias_lift D hac hb T (fun _ => mass_compensator_l28 ha hA hξ hγ hx hy hu ho hd he T) hf
  have hz := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a 0)
  have hj : testedJumps D Z W T =ᵐ[Q]
      fun ω => ∫⁻ p in before T, f (rearrange (ω,p)) ∂D.N ω := by
    filter_upwards [log_mass_jumps_l28 hA hξ hγ hx hy hu ho hd he T,
      (unit_singletons D).filter_mono hac.ae_le,hz.filter_mono hac.ae_le] with ω hlog hp h₀
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (before_meas T),ae_restrict_of_ae hp,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp h₀)] with p ht h₁ h₂
    have heq := hlog.2.1 p (h₁.trans_ne one_ne_zero) (pos_of_ne_zero h₂) ht
    exact congrArg (fun x : ℝ => ENNReal.ofReal (W (p.1,ω)) * ENNReal.ofReal (x^2)) heq
  refine ⟨h.1.congr hj.symm,(lintegral_congr_ae hj).trans (h.2.trans ?_)⟩
  have hm : Measurable (fun z => ENNReal.ofReal (b z) * f (rearrange z)) :=
    hb.measurable.ennreal_ofReal.mul (hf.comp (pred_rearrange (F := F)))
  rw [lintegral_prod _ hm.aemeasurable,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω => ?_
  have hr : Measurable (fun p : Point => R ω p.1 p.2.1 * p.2.2) := by
    have h' := (hb.measurable.comp (measurable_prodMk_left (x := ω))).sub
      (measurable_const (a := (1:ℝ)))
    convert h' using 1
    funext p
    simp only [Pi.sub_apply,Function.comp_apply,jumpFactor,add_sub_cancel_left,R,b,mul_comm]
  refine Eq.trans ?_ (weighted_log_square a W ω T (H := R) (relative_nonneg ω) hr
    (hw'.measurable.comp measurable_prodMk_left))
  refine lintegral_congr fun p => ?_
  simp only [f,rearrange,b,jumpFactor,logSquare,R,mul_comm p.2.2]
  rw [mul_left_comm,mul_comm (ENNReal.ofReal (1 + _)),
    ← ENNReal.ofReal_mul (sq_nonneg _),mul_comm (_ ^ 2 : ℝ)]

end Unified.Local16
end
end

/- Unified/Local16/LogStop.lean at 710c9d1, SHA256 5c128e9f65592baace36334cece334b68b7626e6c3466d7362ee796a3cb4ab78 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
  Unified.Couple Unified.BridgeScale
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ}

theorem relative_driver_pred_l28 (ha : MeasurableSet A)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v) :
    MarkedPredictable F (driver (relative A ξ γ X Y u v)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h := (relative_pred_l28 ha hx hy).comp
    (measurable_fst.prodMk (measurable_snd.fst :
      Measurable (fun z : (ℝ≥0 × Ω) × ℝ × ℝ => z.2.1)))
  exact h.mul (measurable_snd.snd.max measurable_const)

theorem stopped_log_square_l28 [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A)
    (hξ : 0 < ξ) (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let τ := costStop a (driver R)
    (∀ n, IsStoppingTime F (fun ω => (τ n ω : WithTop ℝ≥0))) ∧
    (∀ ω, Monotone (fun n => τ n ω)) ∧
    (∀ᵐ ω ∂Q, ∀ᶠ n in atTop, T ≤ τ n ω) ∧
    ∀ n, (∫⁻ ω, testedJumps D Z (through (τ n)) T ω ∂Q) =
        ENNReal.ofReal (c₂ a) * ∫⁻ ω, amplitudeClock a R 0 (min (τ n ω) T) ω ∂Q ∧
      (∫⁻ ω, testedJumps D Z (through (τ n)) T ω ∂Q) < ∞ := by
  intro R Z Q τ
  have hp : MarkedPredictable F (driver R) := relative_driver_pred_l28 ha hx hy
  have ht := costStop_stop hp a
  have hu := regularized_root_l28 ha (hA.measure_lt_top (μ := volume)).ne hξ
    ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1) hγ.2 hx
  have hq : IsProbabilityMeasure Q :=
    (mass_bias_l28 hA hx hy hu (lower_root_l28 hξ hγ hx hy ho hu) ho hd he T).1
  refine ⟨ht,costStop_mono a (driver R),?_,?_⟩
  · filter_upwards [relative_under_bias_l28 hA hξ hγ hx hy hu ho hd he T] with ω hw
    have hc : spent a (driver R) ω T < ∞ := by
      have hf : amplitudeClock a R 0 T ω < ∞ := hw.1
      rw [← recover_clock a hp,ENNReal.mul_lt_top_iff] at hf
      rcases hf with h|h|h
      · exact h.2
      · exact ((ENNReal.inv_ne_zero.mpr (C_lt_top a).ne) h).elim
      · exact h.trans_lt ENNReal.zero_lt_top
    obtain ⟨k,hk⟩ := exists_nat_gt T
    obtain ⟨j,hj⟩ := ENNReal.exists_nat_gt hc.ne
    filter_upwards [eventually_ge_atTop k,eventually_ge_atTop j] with n hn hj'
    exact costStop_ge (hk.le.trans (Nat.cast_le.mpr hn)) (hj.le.trans (Nat.cast_le.mpr hj'))
  · intro n
    have h := (log_square_compensation_l28 ha hA hξ hγ hx hy ho hd he (through_pred (ht n)) T).2
    simp_rw [testedClock_stop] at h
    refine ⟨h,h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)⟩
    have hb (ω) : amplitudeClock a R 0 (min (τ n ω) T) ω ≤ (C a)⁻¹ * n := by
      rw [← recover_clock a hp]
      exact mul_le_mul_right ((spent_mono _ _ _ (min_le_left ..)).trans
        (costStop_bound a (driver R) n ω)) _
    refine lt_of_le_of_lt (lintegral_mono hb) ?_
    rw [lintegral_const,measure_univ,mul_one]
    exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr (C_pos a).ne').lt_top
      (ENNReal.natCast_ne_top _).lt_top

end Unified.Local16
end
end

/- Unified/Local16/LogActual.lean at 710c9d1, SHA256 fc13ae48a4df2417626206338dd5fc172c676c17d53600a1f1a1ec4691cfb260 -/
section
open MeasureTheory Set Filter Topology Real Unified.Stable Unified.Stable.Laplace Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ}

theorem log_actual_l28 [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let L := fun t => driftCorrected a Z R (min t T)
    ∀ᵐ ω ∂Q,
      IsCadlag (fun t => L t ω) ∧
      (∀ t : ℝ≥0, 0 < t → t ≤ T →
        L t ω - Function.leftLim (fun r => L r ω) t =
        log (Z t ω) - Function.leftLim (fun r => log (Z r ω)) t) ∧
      (∀ p : Point, D.N ω {p} ≠ 0 → 0 < p.1 → p.1 ≤ T →
        L p.1 ω - Function.leftLim (fun r => L r ω) p.1 =
          log (1 + p.2.2 * R ω p.1 p.2.1)) ∧
      (∀ t : ℝ≥0, 0 < t → t ≤ T → (∀ p : Point, p.1 = t → D.N ω {p} = 0) →
        L t ω = Function.leftLim (fun r => L r ω) t) ∧
      ∀ t : ℝ≥0, 0 < t → t ≤ T → Function.leftLim (fun r => L r ω) t ≤ L t ω := by
  intro R Z Q L
  have hu := regularized_root_l28 ha (hA.measure_lt_top (μ := volume)).ne hξ
    ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1) hγ.2 hx
  have hv := lower_root_l28 hξ hγ hx hy ho hu
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hm : Measurable (powerRate a R) :=
    (rate_predictable a (relative_driver_pred_l28 ha hx hy)).mono
      (SheTheorem.predictable_le_ambient F) le_rfl
  filter_upwards [(mass_bias_l28 hA hx hy hu hv ho hd he T).2.1,
    relative_under_bias_l28 hA hξ hγ hx hy hu ho hd he T,
    (ratio_paths_l28 hx hy d).filter_mono hac.ae_le,
    log_mass_jumps_l28 hA hξ hγ hx hy hu ho hd he T] with ω hb hf hc hj
  obtain ⟨b,hb,hl⟩ := hb
  have hg := log_cadlag (T := T) hc (div_pos hb hd)
    (fun r hr => div_le_div_of_nonneg_right (hl r hr).1 hd.le)
  have hk : Continuous (fun r => c₁ a * (amplitudeClock a R 0 (min r T) ω).toReal) :=
    continuous_const.mul (cum_continuous (T := T) (f := fun r => powerRate a R (r,ω))
      (hm.comp measurable_prodMk_right) hf.1)
  have hu' (t : ℝ≥0) (ht : 0 < t) (hT : t ≤ T) :=
    drift_jumps (L := fun r => log (Z r ω))
      (K := fun r => c₁ a * (amplitudeClock a R 0 r ω).toReal) hg hk ht hT
  exact ⟨hg.sub hk.isCadlag,hu',
    fun p hp ht hT => (hu' _ ht hT).trans (hj.2.1 p hp ht hT),
    fun t ht hT h => sub_eq_zero.mp ((hu' t ht hT).trans (sub_eq_zero.mpr (hj.2.2.1 t ht hT h))),
    fun t ht hT => sub_nonneg.mp ((sub_nonneg.mpr (hj.2.2.2 t ht hT)).trans_eq
      (hu' t ht hT).symm)⟩

end Unified.Local16
end
end
