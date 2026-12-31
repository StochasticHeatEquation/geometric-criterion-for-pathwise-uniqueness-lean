import Unified.Local16.UniformClockRootClock

/- The L¹ budget is taken at the actual mass. Only the final absorption
   replaces that mass with its upper bound. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Unified.Conv
namespace Unified.Local16.ClockRoot
open RootAux

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {a γ : ℝ} {u v : Paths.Field Ω}
    {m C : ℝ≥0∞} {μ : FiniteMeasure ℝ} {M : ℝ≥0} {U : Ω → Conv.Space}

def Growth (T : ℝ≥0) (P : Measure Ω) (a γ : ℝ) (u v : Paths.Field Ω) :=
  ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, Clock.power v a ω p ≤ Clock.power u (a*γ) ω p

def PreEq (P : Measure Ω) (T : ℝ≥0) (a : ℝ) (v u : Paths.Field Ω)
    (m : ℝ≥0∞) (U : Ω → Conv.Space) :=
  ∀ᵐ ω ∂P, ∀ᵐ z ∂Clock.spaceTime (hit T a v m ω), U ω z = (u z.1.toNNReal ω z.2 : ℝ)

def R (P : Measure Ω) (U : Ω → Conv.Space) := ∫⁻ ω, ‖U ω‖ₑ ∂P
def Y (P : Measure Ω) (T : ℝ≥0) (a : ℝ) (v : Paths.Field Ω) (m : ℝ≥0∞) :=
  ∫⁻ ω, B T a v m ω ^ (1/a:ℝ) ∂P

theorem Y_fin (ha : 0 < a) (hm : m ≠ ∞) : Y P T a v m ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity : 0 ≤ 1/a) hm) ?_
  simpa only [Y,lintegral_const,measure_univ,mul_one] using
    lintegral_mono (μ:=P) (fun ω => ENNReal.rpow_le_rpow
      (cap_B (T:=T) (a:=a) (v:=v) (m:=m) ω) (by positivity : 0 ≤ 1/a))

omit [IsProbabilityMeasure P] in
theorem growth_root (ha : 0 < a) (h : Growth T P a γ u v) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, read v ω p ≤ read u ω p ^ γ := by
  filter_upwards [h] with ω hω
  filter_upwards [hω] with p hp
  change read v ω p ^ a ≤ read u ω p ^ (a*γ) at hp
  have hi := ENNReal.rpow_le_rpow hp (inv_nonneg.mpr ha.le)
  rwa [← ENNReal.rpow_mul,← ENNReal.rpow_mul,mul_inv_cancel₀ ha.ne',
    ENNReal.rpow_one, show a*γ*a⁻¹ = γ by field_simp] at hi

theorem interpolate_R (h : Admissible a γ) (hu : Paths.PredictableField F.predictable u)
    (hg : Growth T P a γ u v) (hl : MassBudget P T μ u)
    (hm : Measurable U) (he : PreEq P T a v u m U) :
    Y P T a v m ≤ ((T:ℝ≥0∞) * μ.toMeasure univ) ^ expL a γ * (R P U) ^ expH a γ := by
  obtain ⟨hlow,hhigh,hsum,_⟩ := exponents h
  refine le_trans ?_ ((prob_powers (mass_meas (T:=T) hu) hm.eNorm hlow hhigh
    (hsum.le.trans h.sub.le)).trans (mul_le_mul_left (ENNReal.rpow_le_rpow hl hlow.le) _))
  apply lintegral_mono_ae
  filter_upwards [he,growth_root (zero_lt_one.trans h.lower) hg] with ω hω hw
  rw [B_prefix]
  have hr : Measurable (read u ω) :=
    (read_meas hu).comp ((measurable_const (a:=ω)).prodMk measurable_id)
  apply interpolate h (Clock.spaceTime T) _ hr (ae_restrict_of_ae hw)
  rw [restrict_lt (hit_le ω)]
  exact field_norm_bound hω

/-- At j = 1 only the first-power mass budget enters the root moment. -/
theorem endpoint (h : Admissible a γ) (hj : a*γ = 1)
    (hu : Paths.PredictableField F.predictable u) (hg : Growth T P a γ u v)
    (hl : MassBudget P T μ u) :
    Y P T a v m ≤ ((T:ℝ≥0∞) * μ.toMeasure univ) ^ (1/a:ℝ) := by
  have ha : 0 < 1/a := one_div_pos.mpr (zero_lt_one.trans h.lower)
  refine le_trans ?_ ((prob_power ha ((div_le_one (zero_lt_one.trans h.lower)).mpr h.lower.le)
    (mass_meas (T:=T) hu)).trans (ENNReal.rpow_le_rpow hl ha.le))
  apply lintegral_mono_ae
  filter_upwards [hg] with ω hw
  apply ENNReal.rpow_le_rpow _ ha.le
  refine (accrued_mono a v ω (hit_le ω)).trans ?_
  apply lintegral_mono_ae
  filter_upwards [hw] with p hp
  simpa only [hj, Clock.power, ENNReal.rpow_one, read] using hp

def heatRadius (T : ℝ≥0) :=
  ENNReal.ofReal (Real.sqrt (Real.sqrt (T:ℝ) / Real.sqrt Real.pi))

theorem radius_fin (T : ℝ≥0) : heatRadius T ≠ ∞ := ENNReal.ofReal_ne_top

theorem atom_bound (T s : ℝ≥0) (x : ℝ) : ‖Conv.atom T s x‖ₑ ≤ heatRadius T := by
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Conv.atom_norm_sq,Real.sq_sqrt (by positivity)]
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (sub_le_self _ s.val_nonneg))
    (Real.sqrt_nonneg _)

def bound (T : ℝ≥0) (a γ : ℝ) (M : ℝ≥0) (C : ℝ≥0∞) :=
  budget a γ ((T:ℝ≥0∞)*M) C (heatRadius T * M)

theorem bound_fin (h : Admissible a γ) (hc : C ≠ ∞) : bound T a γ M C ≠ ∞ :=
  budget_finite h (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) hc
    (ENNReal.mul_ne_top (radius_fin _) ENNReal.coe_ne_top)

structure Estimate (P : Measure Ω) (T : ℝ≥0) (a γ : ℝ) (μ : FiniteMeasure ℝ)
    (M : ℝ≥0) (C : ℝ≥0∞) (v : Paths.Field Ω) (m : ℝ≥0∞) (U : Ω → Conv.Space) : Prop where
  Y_finite : Y P T a v m ≠ ∞
  R_finite : R P U ≠ ∞
  mild : R P U ≤ heatRadius T * μ.toMeasure univ + C * Y P T a v m
  interp : Y P T a v m ≤ ((T:ℝ≥0∞)*μ.toMeasure univ) ^ expL a γ * R P U ^ expH a γ
  low : a*γ = 1 → Y P T a v m ≤ ((T:ℝ≥0∞)*μ.toMeasure univ) ^ (1/a:ℝ)
  total : R P U + Y P T a v m ≤ bound T a γ M C

theorem estimate (h : Admissible a γ) (hc : C ≠ ∞) (hm : m ≠ ∞)
    (hM : μ.toMeasure univ ≤ (M:ℝ≥0∞)) (hu : Paths.PredictableField F.predictable u)
    (hg : Growth T P a γ u v) (hl : MassBudget P T μ u)
    (hU : Measurable U) (he : PreEq P T a v u m U)
    (htri : R P U ≤ heatRadius T * μ.toMeasure univ + C * Y P T a v m) :
    Estimate P T a γ μ M C v m U := by
  have fy := Y_fin (P:=P) (T:=T) (v:=v) (zero_lt_one.trans h.lower) hm
  have fr := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (radius_fin _)
    (measure_ne_top _ _), ENNReal.mul_ne_top hc fy⟩) htri
  have hi := interpolate_R h hu hg hl hU he
  refine ⟨fy,fr,htri,hi,fun hj => endpoint h hj hu hg hl,?_⟩
  apply close h (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) hc fr
  · exact htri.trans (add_le_add (mul_le_mul_right hM _) le_rfl)
  · exact hi.trans (mul_le_mul_left (ENNReal.rpow_le_rpow (mul_le_mul_right hM _)
      (exponents h).1.le) _)

omit [IsProbabilityMeasure P] in
theorem remove (hv : Paths.PredictableField F.predictable v)
    (hf : ∀ᵐ ω ∂P, accrued a v ω T ≠ ∞)
    (U : ℕ → Ω → Conv.Space) (hm : ∀ n, Measurable (U n))
    (he : ∀ n : ℕ, PreEq P T a v u (n+1) (U n))
    (hb : ∀ n : ℕ, R P (U n) + Y P T a v (n+1) ≤ C)
    (hu : Paths.PredictableField F.predictable u) :
    (∫⁻ ω, fullNorm T u ω ∂P) + (∫⁻ ω, accrued a v ω T ^ (1/a:ℝ) ∂P) ≤ C := by
  have hu' : Measurable (fullNorm T u) := ((accrued_past hu 2 T).mono (F.le T) le_rfl).pow_const _
  rw [← lintegral_add_left hu']
  let Z (n : ℕ) (ω : Ω) := ‖U n ω‖ₑ + B T a v (n+1) ω ^ (1/a:ℝ)
  apply fatou (X:=Z) (accrued a v) (ae_of_all _ (accrued_mono a v)) hf
    (fun n => (hm n).eNorm.add ((B_meas hv).pow_const _))
  · filter_upwards [ae_all_iff.mpr he] with ω hw n ht
    change hit T a v (n+1) ω = T at ht
    have hi := field_norm_bound (hw n)
    unfold Z B
    rw [ht] at hi ⊢
    exact add_le_add hi le_rfl
  · intro n
    unfold Z
    rw [lintegral_add_left (hm n).eNorm]
    exact hb n

end Unified.Local16.ClockRoot
