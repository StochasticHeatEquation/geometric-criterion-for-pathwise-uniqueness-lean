import Unified.Local16.WhiteStripMomentAgreement

/-! A sublinear bound with constants chosen before the stopping level. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified.Conv
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Local16.WhiteStripMoment
open Unified.Local17.Short
open Theory05.Walsh.Shift

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P Q : Measure Ω} {T r : ℝ≥0} {D b γ q M K N : ℝ}
  {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
  {A : ℝ →ᵇ ℝ}

def fixed (M q : ℝ) :=
  (2:ℝ≥0∞)^q * ENNReal.ofReal (2 * Weighted.C * M)^q

def slope (D γ q : ℝ) :=
  (2:ℝ≥0∞)^q * ENNReal.ofReal (Tail.gaussConst q) * coeff D γ ^ (q/2)

def bound (D γ q M : ℝ) := 2 * fixed M q + Single.allowance (2 * slope D γ q) γ

theorem slope_ne (D : ℝ) (hg : γ < 1) (hq : 0 ≤ q) : slope D γ q ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq ENNReal.ofNat_ne_top)
    ENNReal.ofReal_ne_top) (ENNReal.rpow_ne_top_of_nonneg (by positivity) (coeff_ne D hg))

theorem bound_ne (D M : ℝ) (hg : 0 < γ) (hg' : γ < 1) (hq : 0 ≤ q) : bound D γ q M ≠ ∞ :=
  ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hq ENNReal.ofNat_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg hq ENNReal.ofReal_ne_top)),
    Single.allowance_finite (ENNReal.mul_ne_top (by norm_num) (slope_ne D hg' hq)) hg.le hg'⟩

theorem clock_power (hd : 4 ≤ D) (hT : (T:ℝ) < 1) (hb : 0 ≤ b)
    (hg : 0 < γ) (hg' : γ < 1) (hu : Paths.PredictableField F.predictable u)
    (n : ℕ) (hq : 0 ≤ q) (ω : Ω) :
    Tail.clock 2 0 T (clipped hd hT b γ u n) ω ^ (q/2) ≤
      coeff D γ ^ (q/2) * (R D b u T n ω ^ q) ^ γ := by
  have hp : 0 ≤ q/2 := by positivity
  apply (ENNReal.rpow_le_rpow (clock_bound hd hT hb hg hg' hu n ω) hp).trans_eq
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp,← ENNReal.rpow_mul,← ENNReal.rpow_mul,
    show 2 * γ * (q/2) = q*γ by ring]

variable [IsProbabilityMeasure Q] [F.IsRightContinuous] [F.IsComplete Q]
  {V : WhiteNoise Q F} {J L : ℝ≥0 → Ω → Space}

theorem recursion (hd : 4 ≤ D) (hT : (T:ℝ) < 1) (hg : 0 < γ) (hg' : γ < 1)
    (hu : Paths.PredictableField F.predictable u) (hm : Gaussian.pair μ (heatKernel D) ≤ M)
    (hq : 1 ≤ q) (n : ℕ)
    {hp : Tail.Pred F (Damped.input (Damped.rate A T) T γ u)}
    {hf : ∀ᵐ ω ∂Q, Tail.clock 2 0 T (Damped.input (Damped.rate A T) T γ u) ω ≠ ∞}
    (hL : Tail.Walsh V basis hp hf L)
    (he : ∀ᵐ ω ∂Q, Damped.Formula T hT.le μ u A N J L ω) :
    let Z := R D (Damped.rate A T) u T n
    (∫⁻ ω, Z ω ^ q ∂Q) ≤ fixed M q + slope D γ q * (∫⁻ ω, (Z ω ^ q) ^ γ ∂Q) := by
  intro Z
  have hb := Damped.rate_nonneg A T
  have hq₀ := zero_le_one.trans hq
  have hc := clip_pred hd hT hb γ hu n
  have hk := clock_finite hd hT hb hg hg' hu n Q
  obtain ⟨Y,hY⟩ := Tail.walsh_exists basis V hc hk
  have ha := agreement hd hT hu hL hY
  have hmax := hY.gaussian_maximal_clock MeasurableSet.univ hq
  rw [Measure.restrict_univ] at hmax
  let C := ENNReal.ofReal (2 * Weighted.C * M)
  trans ∫⁻ ω, (2:ℝ≥0∞)^q * (C^q + Tail.maximum 0 T Y ω ^ q) ∂Q
  · apply lintegral_mono_ae
    filter_upwards [he,ha,hY.zero] with ω hw hω hzero
    have hY' : ‖Y T ω‖ₑ ≤ Tail.maximum 0 T Y ω := by
      refine le_iSup_of_le (T:ℝ) (le_iSup_of_le (show (T:ℝ) ∈ Icc ((0:ℝ≥0):ℝ) T from
        ⟨T.2,le_rfl⟩) ?_)
      simp only [Real.toNNReal_coe,hzero 0 le_rfl,sub_zero,le_refl]
    have hZ : Z ω ≤ C + Tail.maximum 0 T Y ω :=
      (strip_bound hd hT hm hw (stop_le ..) hω).trans (add_le_add le_rfl hY')
    exact (ENNReal.rpow_le_rpow hZ hq₀).trans
      (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hq₀)
  · rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq₀ ENNReal.ofNat_ne_top),
      lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
    have hp' : (∫⁻ ω, Tail.maximum 0 T Y ω ^ q ∂Q) ≤
        ENNReal.ofReal (Tail.gaussConst q) *
          (coeff D γ^(q/2) * ∫⁻ ω, (Z ω ^ q) ^ γ ∂Q) := by
      refine hmax.trans (mul_le_mul_right ?_ _)
      rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity) (coeff_ne D hg'))]
      exact lintegral_mono (clock_power hd hT hb hg hg' hu n hq₀)
    apply (mul_le_mul_right (add_le_add le_rfl hp') _).trans_eq
    simp only [fixed,C,slope,mul_add,mul_assoc]

theorem damped_bound (hd : 4 ≤ D) (hT : (T:ℝ) < 1) (hg : 0 < γ) (hg' : γ < 1)
    (hu : Paths.PredictableField F.predictable u) (hm : Gaussian.pair μ (heatKernel D) ≤ M)
    (hq : 1 ≤ q)
    {hp : Tail.Pred F (Damped.input (Damped.rate A T) T γ u)}
    {hf : ∀ᵐ ω ∂Q, Tail.clock 2 0 T (Damped.input (Damped.rate A T) T γ u) ω ≠ ∞}
    (hL : Tail.Walsh V basis hp hf L)
    (he : ∀ᵐ ω ∂Q, Damped.Formula T hT.le μ u A N J L ω)
    (hx : ∀ᵐ ω ∂Q, ∀ᶠ n in atTop, R D (Damped.rate A T) u T n ω =
      Weighted.l2 T (U D (Damped.rate A T) u ω)) :
    (∫⁻ ω, Weighted.l2 T (U D (Damped.rate A T) u ω) ^ q ∂Q) ≤ bound D γ q M := by
  have hq₀ := zero_le_one.trans hq
  let b := Damped.rate A T
  have hme (n : ℕ) := (R_meas D b hu T n).pow_const q
  have hbound (n : ℕ) : (∫⁻ ω, R D b u T n ω ^ q ∂Q) ≤ bound D γ q M :=
    Single.absorb (slope_ne D hg' hq₀) hg.le hg' (R_finite D b hu T n hq₀)
      (recursion hd hT hg hg' hu hm hq n hL he)
  refine (lintegral_mono_ae ?_).trans ((lintegral_liminf_le (u:=atTop) hme).trans
    ((liminf_le_limsup).trans (limsup_le_of_le (h:=Eventually.of_forall hbound))))
  filter_upwards [hx] with ω hω
  have hlim : Tendsto (fun n => R D b u T n ω ^ q) atTop
      (𝓝 (Weighted.l2 T (U D b u ω) ^ q)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hω] with n hn
    exact congrArg (fun z : ℝ≥0∞ => z ^ q) hn.symm
  exact hlim.liminf_eq.symm.le

end Unified.Local16.WhiteStripMoment
