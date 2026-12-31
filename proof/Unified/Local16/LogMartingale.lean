import Unified.Local16.LogMean

/-! The actual drift-corrected logarithm is a true martingale on each
fixed horizon under the mass-biased law and the original filtration. -/
open MeasureTheory ProbabilityTheory Set Filter Real Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P Q : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} {T : ℝ≥0}

theorem horizon_martingale [IsProbabilityMeasure Q] {L : ℝ≥0 → Ω → ℝ}
    (ha : Adapted F L) (hi : ∀ t ≤ T, Integrable (L t) Q)
    (he : ∀ s t, s ≤ t → t ≤ T → ∀ B : Set Ω, MeasurableSet[F s] B →
      (∫ ω in B, L t ω ∂Q) = ∫ ω in B, L s ω ∂Q) :
    Martingale (fun t => L (min t T)) F Q := by
  have hm (r) : Measurable[F r] (L (min r T)) :=
    (ha _).mono (F.mono (min_le_left ..)) le_rfl
  refine ⟨fun t => (hm t).stronglyMeasurable,?_⟩
  intro s t hst
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi _ (min_le_right ..))
    (fun _ _ _ => (hi _ (min_le_right ..)).integrableOn) ?_ (hm s).aestronglyMeasurable).symm
  intro B hB _
  rcases le_total s T with hs|hs
  · rw [min_eq_left hs]
    exact (he _ _ (le_min hst hs) (min_le_right ..) B hB).symm
  · rw [min_eq_right hs,min_eq_right (hs.trans hst)]

def driftCorrected (a : Index) (Z : ℝ≥0 → Ω → ℝ) (R : Ω → ℝ≥0 → ℝ → ℝ)
    (t : ℝ≥0) (ω : Ω) :=
  log (Z t ω) - c₁ a * (amplitudeClock a R 0 t ω).toReal

theorem log_martingale [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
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
  have hu := regularized_root ha (hA.measure_lt_top (μ := volume)).ne hξ hp hγ.2 hx
  have hv := lower_root hξ hγ hx hy ho hu
  have hm : Martingale Z F P := ratio_martingale hA hx hy hu hv d
  have hq : IsProbabilityMeasure Q := (mass_bias hA hx hy hu hv ho hd he T).1
  have hlog (r) (hr : r ≤ T) : MemLp (fun ω => log (Z r ω)) 2 Q :=
    regularized_log_two ha hA hξ hγ hx hy ho hd hr
  let K := fun r => amplitudeClock a R 0 r
  have hk : Adapted F K := clock_adapted (relative_driver_pred ha hx hy) a
  have hme (r) : Measurable (K r) := (hk r).mono (F.le r) le_rfl
  have hfin (r) (hr : r ≤ T) : (∫⁻ ω, K r ω ∂Q) < ∞ := by
    simpa only [Measure.restrict_univ] using (entropy_balance ha hA hξ hγ hx hy ho hd he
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
    have hmean := log_mean ha hA hξ hγ hx hy ho hd he hst ht hB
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
    have h₂ := (entropy_balance ha hA hξ hγ hx hy ho hd he hst ht hB).2
    rw [hz t ht,hz s hs,hadd,ENNReal.toReal_add h₁.ne h₂.ne]
    change (∫ ω in B, log (Z t ω) ∂Q) = (∫ ω in B, log (Z s ω) ∂Q) +
      c₁ a * (∫⁻ ω in B, amplitudeClock a R s t ω ∂Q).toReal at hmean
    rw [hmean]
    ring
  · have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
    filter_upwards [(ratio_initial hx hy hd he).filter_mono hac.ae_le] with ω hw
    simp [L,driftCorrected,Z,hw,amplitudeClock]

end Unified.Local16
