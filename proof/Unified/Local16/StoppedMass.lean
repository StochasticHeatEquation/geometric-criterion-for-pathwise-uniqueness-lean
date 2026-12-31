import Unified.Local16.TrueMass
import Unified.ResolvePoissonStop

/-! Without assuming a root moment, first stop at the original cost.
All jump contributions at the crossing instant are retained. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
  Unified.Couple Unified.BridgeScale
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {H : Ω → ℝ≥0 → ℝ → ℝ} {I : ℝ≥0 → Ω → ℝ}
  [F.IsComplete P] [F.IsRightContinuous]

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem recover_clock (a : Index) (hp : MarkedPredictable F (driver H)) (T : ℝ≥0) (ω : Ω) :
    (C a)⁻¹ * spent a (driver H) ω T = amplitudeClock a H 0 T ω := by
  unfold driver
  rw [spent_amplitude (H := H) a ω T (hp.measurable.comp measurable_prodMk_left),
    ← mul_assoc,ENNReal.inv_mul_cancel (C_pos a).ne' (C_lt_top a).ne,one_mul]
  rfl

theorem cost_martingale (hi : Compensated D (driver H) I) (n : ℕ) :
    Martingale (fun t ω => I (min (costStop a (driver H) n ω) t) ω) F P := by
  let τ := costStop a (driver H) n
  let G := fun ω t y => if t ≤ τ ω then H ω t y else 0
  have he : driver G = driver H - (later τ).indicator (driver H) := by
    funext z
    by_cases h : z.2.1 ≤ τ z.1 <;> simp [driver,G,later,indicator,← not_le,h]
  have hj : Compensated D (driver G) (fun t ω => I (min (τ ω) t) ω) := by
    have h := hi.sub (hi.after_stop (costStop_stop hi.predictable a n))
    rw [he]
    convert h using 1
    funext t ω
    simp only [Pi.sub_apply,sub_sub_cancel,τ]
  refine root_martingale hj fun T => ?_
  have hne := ENNReal.inv_ne_top.mpr (C_pos a).ne'
  have hp := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).le
  have h (ω : Ω) : amplitudeClock a G 0 T ω ≤ (C a)⁻¹ * n := by
    have hh := recover_clock a hj.predictable T ω
    rw [← hh,he,spent_stop]
    exact mul_le_mul_right ((spent_mono _ _ _ (min_le_left ..)).trans
      (costStop_bound a (driver H) n ω)) _
  refine lt_of_le_of_lt (lintegral_mono (fun ω => ENNReal.rpow_le_rpow (h ω) hp)) ?_
  rw [lintegral_const,measure_univ,mul_one]
  exact ENNReal.rpow_lt_top_of_nonneg hp (ENNReal.mul_ne_top hne (ENNReal.natCast_ne_top _))

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem cost_cover {g : Ω × Point → ℝ} (hi : Compensated D g I) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, t ≤ costStop a g n ω := by
  filter_upwards [hi.localCost t] with ω hw
  obtain ⟨k,hk⟩ := exists_nat_gt t
  obtain ⟨j,hj⟩ := ENNReal.exists_nat_gt hw.ne
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop j] with n hn hj'
  exact costStop_ge (hk.le.trans (Nat.cast_le.mpr hn)) (hj.le.trans (Nat.cast_le.mpr hj'))

variable {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
    {A : Set ℝ} {ξ γ : ℝ}

theorem mass_first (hA : Bornology.IsBounded A)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (T : ℝ≥0) :
    (∫⁻ ω, ((X T ω).mass : ℝ≥0∞) ∂P) ≤ (μ.mass : ℝ≥0∞) := by
  let G := fun w s y => shifted A ξ γ y (u s w y)
  have hi : Compensated D (driver G) (massNoise X μ) := by
    have he : driver G = markTest (shifted A ξ γ) u (fun _ => 1) := by
      funext z
      simp only [driver,G,markTest,testField,one_mul]
    rw [he]
    exact constant_equation hA hx
  let Y := fun (n : ℕ) (t : ℝ≥0) (ω : Ω) =>
    ((X (min (costStop a (driver G) n ω) t) ω).mass : ℝ)
  have hm (n) : Martingale (Y n) F P := by
    have h := (cost_martingale hi n).add (martingale_const F P (μ.mass : ℝ))
    convert h using 1
    funext t ω
    simp only [Y,Pi.add_apply,massNoise,sub_add_cancel]
  have he (n) : (∫⁻ ω, ENNReal.ofReal (Y n T ω) ∂P) = (μ.mass : ℝ≥0∞) := by
    have h := (hm n).setIntegral_eq (show 0 ≤ T from bot_le) MeasurableSet.univ
    rw [setIntegral_univ,setIntegral_univ] at h
    have h₀ : Y n 0 =ᵐ[P] fun _ => (μ.mass : ℝ) := by
      filter_upwards [hx.paths.initial] with ω hw
      simp [Y,hw]
    rw [← ofReal_integral_eq_lintegral_ofReal ((hm n).integrable T)
      (ae_of_all _ fun _ => NNReal.coe_nonneg _),← h,integral_congr_ae h₀]
    simp
  have hv (n) := (((hm n).1 T).measurable.mono (F.le T) le_rfl).ennreal_ofReal
  refine le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le (u := atTop) hv).trans
    ((liminf_le_limsup).trans (limsup_le_of_le (h := Eventually.of_forall fun n => (he n).le))))
  filter_upwards [cost_cover hi T] with ω hw
  refine le_liminf_of_le (h := ?_)
  filter_upwards [hw] with n hn
  simp [Y,min_eq_right hn]

end Unified.Local16
