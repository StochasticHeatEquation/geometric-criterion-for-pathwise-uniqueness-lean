import DotBias6.Weak06

/- Unified/Local16/PowerPeak.lean at 710c9d1, SHA256 c7fd8b1daab5176499b5560479ee97c4f3d9054ad54f82a1a3a01e03902a341a -/
section
open MeasureTheory Set Filter Topology SheTheorem Unified.Stable Unified.Couple
  Unified.Couple.Lip Unified.Conv Unified.Tail
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ q : ℝ} {H : Ω → ℝ≥0 → ℝ → ℝ} {I : ℝ≥0 → Ω → ℝ}

theorem regularized_power_peak_l28 [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 0 < γ) (hg : γ < 1) (hx : L28Jump D (shifted A ξ γ) μ X u)
    (hq : 1 ≤ q) (hqa : q < a.val) (hprod : γ * q ≤ 1) (T : ℝ≥0) :
    (∫⁻ ω, peak (size (massNoise X μ)) T ω ^ q ∂P) < ∞ := by
  let G := fun w s y => shifted A ξ γ y (u s w y)
  have hi : Compensated D (driver G) (massNoise X μ) := by
    have he : driver G = markTest (shifted A ξ γ) u (fun _ => 1) := by
      funext z
      simp only [driver,G,markTest,testField,one_mul]
    rw [he]
    exact constant_equation_l28 hA hx
  apply power_peak hi hq hqa
  let R := fun ω => eLpNorm (slice (diff u 0) ω) 2 (Clock.spaceTime T)
  let K := factor (a.val * γ) A T
  have hV := (hA.measure_lt_top (μ := volume)).ne
  have hα := zero_lt_one.trans a.property.1
  have hq' := zero_lt_one.trans_le hq
  have hp := mul_pos hγ hq'
  have hf : K ^ (γ*q) < ∞ := ENNReal.rpow_lt_top_of_nonneg hp.le (factor_finite (mul_pos hα hγ)
    ((mul_le_of_le_one_right hα.le hg.le).trans a.property.2.le) (Or.inr hV) T)
  have he : (∫⁻ ω, R ω ∂P) < ∞ := Single.energy_finite_l28 ha hV hξ hγ hg hx T
  have h (ω) : amplitudeClock a G 0 T ω ^ (q/a.val) ≤ K ^ (γ*q) * (1 + R ω) := by
    have hu := ENNReal.rpow_le_rpow (scalar_power_clock a ha hξ hγ hg.le hx.paths.predictable T ω)
      hq'.le
    rw [← ENNReal.rpow_mul,show 1/a.val*q = q/a.val by ring,
      ENNReal.mul_rpow_of_nonneg _ _ hq'.le,← ENNReal.rpow_mul,← ENNReal.rpow_mul] at hu
    refine hu.trans (mul_le_mul_right (show R ω ^ (γ*q) ≤ 1 + R ω from ?_) _)
    rcases le_total (R ω) 1 with h|h
    · exact (ENNReal.rpow_le_one h hp.le).trans le_self_add
    · exact (ENNReal.rpow_le_rpow_of_exponent_le h hprod).trans
        (by rw [ENNReal.rpow_one]; exact le_add_self)
  refine lt_of_le_of_lt (lintegral_mono h) ?_
  rw [lintegral_const_mul' _ _ hf.ne,lintegral_add_left measurable_const,
    lintegral_const,measure_univ,one_mul]
  exact ENNReal.mul_lt_top hf (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,he⟩)

end Unified.Local16
end
end

/- Unified/Local16/RatioPower.lean at 710c9d1, SHA256 bcc811d662ac528d15b9ec96a4fa1f71e71013c48b3ca735b17a23dceb39d78a -/
section
open MeasureTheory Set Filter Topology Unified.Stable Unified.Couple Unified.Tail
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u : Paths.Field Ω} {X Y : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ q d : ℝ}

theorem ratio_power_l28 [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 0 < γ) (hg : γ < 1) (hx : L28Jump D (shifted A ξ γ) μ X u)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (hq : 1 ≤ q) (hqa : q < a.val) (hprod : γ*q ≤ 1) (T : ℝ≥0) :
    (∫⁻ ω, peak (size (ratio X Y d)) T ω ^ q ∂P) < ∞ := by
  let C := ENNReal.ofReal (μ.mass : ℝ)
  let K := (ENNReal.ofReal d)⁻¹
  let U := peak (size (massNoise X μ)) T
  have hp := (zero_lt_one.trans_le hq).le
  have hK : K ^ q < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg hp (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hd).ne')
  have hC : C ^ q < ∞ := ENNReal.rpow_lt_top_of_nonneg hp ENNReal.ofReal_ne_top
  have h₂ : (2:ℝ≥0∞)^q < ∞ := ENNReal.rpow_lt_top_of_nonneg hp (by norm_num)
  have hu : (∫⁻ ω, U ω ^ q ∂P) < ∞ :=
    regularized_power_peak_l28 ha hA hξ hγ hg hx hq hqa hprod T
  have hf : (∫⁻ ω, (2:ℝ≥0∞)^q * (U ω ^ q + C ^ q) * K ^ q ∂P) < ∞ := by
    rw [lintegral_mul_const' _ _ hK.ne,lintegral_const_mul' _ _ h₂.ne,
      lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top h₂ (ENNReal.add_lt_top.mpr ⟨hu,hC⟩)) hK
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hf
  filter_upwards [ratio_nonneg ho hd] with ω hn
  have hb : peak (size (ratio X Y d)) T ω ≤ (U ω + C) * K := by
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
  refine (ENNReal.rpow_le_rpow hb hp).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp]
  exact mul_le_mul_left (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hp) _

end Unified.Local16
end
end

/- Unified/Local16/EntropyFinite.lean at 710c9d1, SHA256 b0f41341246edff2bc24d978207179b7e8ad827a98d9b88e6f0462d8aaae517a -/
section
open MeasureTheory ProbabilityTheory Set Filter Real Unified.Stable Unified.Couple Unified.Tail
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u : Paths.Field Ω} {X Y : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ : ℝ}

theorem entropy_finite_l28 [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 0 < γ) (hg : γ < 1) (hx : L28Jump D (shifted A ξ γ) μ X u)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ)) (t : ℝ≥0) :
    (∫⁻ ω, ENNReal.ofReal (entropy (massDifference X Y ω t)) ∂P) < ∞ := by
  obtain ⟨q,hq,hqa,hprod⟩ := choose_power a hγ hg
  have hp := ratio_power_l28 ha hA hξ hγ hg hx ho zero_lt_one hq.le hqa hprod t
  let C := (((q-1)/2)^2)⁻¹
  have hc : 0 ≤ C := by unfold C; positivity
  have hf : (∫⁻ ω, ENNReal.ofReal 5 + ENNReal.ofReal C *
      peak (size (ratio X Y 1)) t ω ^ q ∂P) < ∞ := by
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hp⟩
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hf
  filter_upwards [ratio_nonneg ho zero_lt_one] with ω hw
  have hm : 0 ≤ massDifference X Y ω t := by simpa only [ratio,div_one] using hw t
  have hb : ENNReal.ofReal (massDifference X Y ω t) ≤ peak (size (ratio X Y 1)) t ω := by
    have h : size (ratio X Y 1) t ω ≤ peak (size (ratio X Y 1)) t ω :=
      le_iSup_of_le t (le_iSup_of_le le_rfl le_rfl)
    simpa only [size,Real.eNorm_eq_ofReal_abs,ratio,div_one,abs_of_nonneg hm] using h
  refine (ENNReal.ofReal_le_ofReal (entropy_le_power hm hq)).trans ?_
  rw [ENNReal.ofReal_add (by norm_num) (mul_nonneg hc (Real.rpow_nonneg hm _)),
    ENNReal.ofReal_mul hc,← ENNReal.ofReal_rpow_of_nonneg hm (zero_lt_one.trans hq).le]
  exact add_le_add le_rfl (mul_le_mul_right (ENNReal.rpow_le_rpow hb (zero_lt_one.trans hq).le) _)

end Unified.Local16
end
end

/- Unified/Local16/EntropyBalance.lean at 710c9d1, SHA256 048c8c52f1a7ef560b76202c1a25ba6415687fd0b47ff80b90e4a65d3030eb87 -/
section
open MeasureTheory ProbabilityTheory Set Filter Real Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} {s t T : ℝ≥0} {B : Set Ω}

theorem entropy_balance_l28 [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (hst : s ≤ t) (ht : t ≤ T) (hB : MeasurableSet[F s] B) :
    let R := relative A ξ γ X Y u v
    let Q := Bias.law P (ratio X Y d) T
    let H := fun r ω => ENNReal.ofReal (entropy (massDifference X Y ω r))
    (∫⁻ ω in B, H t ω ∂P) = (∫⁻ ω in B, H s ω ∂P) +
        ENNReal.ofReal (c₁ a) * (ENNReal.ofReal d *
          ∫⁻ ω in B, amplitudeClock a R s t ω ∂Q) ∧
      (∫⁻ ω in B, amplitudeClock a R s t ω ∂Q) < ∞ := by
  intro R Q H
  have hp := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1
  have hu := regularized_root_l28 ha (hA.measure_lt_top (μ := volume)).ne hξ hp hγ.2 hx
  have hm := ratio_martingale_l28 hA hx hy hu (lower_root_l28 hξ hγ hx hy ho hu) d
  have hM : Adapted F (fun r ω => massDifference X Y ω r) :=
    fun r => (Clock.measurable_mass.comp (hx.paths.adapted r)).sub
      (Clock.measurable_mass.comp (hy.paths.adapted r))
  have hl : Measurable (leftGap X Y) :=
    ((upperLeft_pred hM).mono (SheTheorem.predictable_le_ambient F) le_rfl).ennreal_toReal
  let G := positiveGap A ξ γ u v
  have hi := positive_gap_equation_l28 hA hξ hp.le hγ.2.le hx hy ho
  have hf : Measurable (powerRate a G) :=
    (rate_predictable a hi.predictable).mono (SheTheorem.predictable_le_ambient F) le_rfl
  have hb : ∀ᵐ ω ∂P.restrict B, amplitudeClock a G 0 t ω < ∞ := by
    apply ae_restrict_of_ae
    filter_upwards [hi.localCost t] with ω hw
    rw [← recover_clock a hi.predictable]
    exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr (BridgeScale.C_pos a).ne').lt_top hw
  have heq : (∫⁻ ω in B, H t ω ∂P) = (∫⁻ ω in B, H s ω ∂P) +
      ∫⁻ r in Ioc s t, ∫⁻ ω in B, priceField a (leftGap X Y) G (r,ω) ∂P ∂timeMeasure :=
    entropy_generator_l28 ha hA hξ hγ hx hy ho hst hB
  have ht' : (∫⁻ ω in B, H t ω ∂P) < ∞ :=
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt (entropy_finite_l28 ha hA hξ hp hγ.2 hx ho t)
  rw [heq] at ht'
  rw [convert_price hl hf hb (ENNReal.add_lt_top.mp ht').2,project_relative_l28 ha hξ hγ hx hy ho hd he hm ht hB]
    at heq
  refine ⟨heq,?_⟩
  by_contra h
  rw [not_lt_top_iff.mp h,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hd).ne',
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (log_constants a).1).ne',add_top] at heq
  exact ht'.ne ((entropy_generator_l28 ha hA hξ hγ hx hy ho hst hB).symm.trans heq)

end Unified.Local16
end
end

/- Unified/Local16/LogVariation.lean at 710c9d1, SHA256 26948636cb960451650df60ba5548f1da3f98737f929304fc482337481257496 -/
section
open MeasureTheory Set Filter Topology Real Unified.Stable Unified.Stable.Laplace Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ}

theorem log_variation_l28 [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let L := fun t => driftCorrected a Z R (min t T)
    (∀ W : ℝ≥0 × Ω → ℝ, Measurable[F.predictable] W →
      AEMeasurable (jumpSquares D L W T) Q ∧
      (∫⁻ ω, jumpSquares D L W T ω ∂Q) =
        ENNReal.ofReal (c₂ a) * ∫⁻ ω, testedClock a R W T ω ∂Q) ∧
    (∫⁻ ω, jumpSquares D L (fun _ => 1) T ω ∂Q) =
        ENNReal.ofReal (c₂ a) * ∫⁻ ω, amplitudeClock a R 0 T ω ∂Q ∧
    (∫⁻ ω, jumpSquares D L (fun _ => 1) T ω ∂Q) < ∞ := by
  intro R Z Q L
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hz := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a 0)
  have h (W : ℝ≥0 × Ω → ℝ) (hw : Measurable[F.predictable] W) :
      AEMeasurable (jumpSquares D L W T) Q ∧
      (∫⁻ ω, jumpSquares D L W T ω ∂Q) =
        ENNReal.ofReal (c₂ a) * ∫⁻ ω, testedClock a R W T ω ∂Q := by
    have hj : jumpSquares D L W T =ᵐ[Q] testedJumps D Z W T := by
      filter_upwards [log_actual_l28 ha hA hξ hγ hx hy ho hd he T,
        hz.filter_mono hac.ae_le] with ω hs h₀
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (before_meas T),
        ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp h₀)] with p ht h₂
      exact congrArg (fun x : ℝ => ENNReal.ofReal (W (p.1,ω)) * ENNReal.ofReal (x^2))
        (hs.2.1 p.1 (pos_of_ne_zero h₂) ht)
    have hh := log_square_compensation_l28 ha hA hξ hγ hx hy ho hd he hw T
    exact ⟨hh.1.congr hj.symm,(lintegral_congr_ae hj).trans hh.2⟩
  have heq := (h (fun _ => 1) measurable_const).2
  have hid (ω) : testedClock a R (fun _ => 1) T ω = amplitudeClock a R 0 T ω := by
    simp [testedClock,amplitudeClock]
  simp_rw [hid] at heq
  refine ⟨h,heq,heq.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)⟩
  simpa only [Measure.restrict_univ] using (entropy_balance_l28 ha hA hξ hγ hx hy ho hd he
    (show 0 ≤ T from bot_le) le_rfl MeasurableSet.univ).2

end Unified.Local16
end
end
