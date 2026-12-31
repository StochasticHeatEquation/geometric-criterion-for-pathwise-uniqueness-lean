import Unified.DotTakeover.RegDensityHeat
import Unified.DotTakeover.RegDensityProject

/- Uniform physical bounds for the stochastic term, before any passage to laws. -/
noncomputable section
open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Conditional (Scheme outside measurable_outside)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight
open scoped NNReal ENNReal Topology Unified.Conv
namespace Group02.RegDensity
set_option maxHeartbeats 800000

open ClockRoot

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T B : ℝ≥0} {μ : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d : ClockRoot.Driver P F a} {c : Scheme a}


def errorBound (T : ℕ) (a γ : ℝ) (B : ℝ≥0) (z ε : ℝ≥0∞) :=
  factor a * (heatRadius T * (z ^ RootAux.expL a γ *
    constant T a γ B ^ RootAux.expH a γ) + ε * constant T a γ B)

theorem error_fin (T : ℕ) (ha : RootAux.Admissible a γ) (B : ℝ≥0)
    {z ε : ℝ≥0∞} (hz : z ≠ ∞) (he : ε ≠ ∞) : errorBound T a γ B z ε ≠ ∞ := by
  have hc := constant_fin ha T B
  obtain ⟨hl,hh,_⟩ := RootAux.exponents ha
  exact ENNReal.mul_ne_top (factor_fin a) (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (ClockRoot.radius_fin T) (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hl.le hz) (ENNReal.rpow_ne_top_of_nonneg hh hc)),
      ENNReal.mul_ne_top he hc⟩)

theorem error_zero (T : ℕ) (ha : RootAux.Admissible a γ) (B : ℝ≥0)
    {ν : ℕ → FiniteMeasure ℝ} (h : Tendsto ν atTop (𝓝 μ)) :
    Tendsto (fun r => errorBound T a γ B (allTail T ν r) (ENNReal.ofReal (1/r))) atTop
      (𝓝 0) := by
  have he : Tendsto (fun r : ℝ => ENNReal.ofReal (1/r)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_id)
  have hc := constant_fin ha T B
  obtain ⟨hl,hh,_⟩ := RootAux.exponents ha
  have hl' := (ENNReal.continuous_rpow_const (y:=RootAux.expL a γ)).continuousAt.tendsto.comp
    (uniform_tail T h)
  have hh' := ENNReal.Tendsto.mul_const (b:=constant T a γ B ^ RootAux.expH a γ) hl'
    (.inr (ENNReal.rpow_ne_top_of_nonneg hh hc))
  have h₁ := ENNReal.Tendsto.const_mul (a:=heatRadius T) hh' (.inr (ClockRoot.radius_fin T))
  have h₂ := ENNReal.Tendsto.mul_const (b:=constant T a γ B) he (.inr hc)
  have h₃ := ENNReal.Tendsto.const_mul (a:=factor a) (h₁.add h₂) (.inr (factor_fin a))
  simpa only [errorBound,Function.comp_def,ENNReal.zero_rpow_of_pos hl,mul_zero,
    zero_mul,add_zero] using h₃

theorem noise_estimate (h : SchemePath d c γ μ Z u) (hb : μ.mass ≤ B)
    {T : ℕ} {N : ℝ≥0 → Ω → Conv.Space}
    (j : d.Integral Conv.basis T (Conv.integrand T 1 (amplitude c γ u)) N)
    {A : Operator} {r : ℝ} {ε z : ℝ≥0∞}
    (he : ε ≠ ∞) (hA : small T A r ε) (hz : heatTail T μ r ≤ z) :
    (∫⁻ ω, ‖A (N T ω)‖ₑ ∂P) ≤ errorBound T a γ B z ε := by
  have ha := (input h).2
  have ha' := zero_lt_one.trans ha.lower
  have hv := amplitude_pred c γ (pred h)
  have hf : ∀ᵐ ω ∂P,
      Tail.clock a 0 T (Conv.integrand T 1 (amplitude c γ u)) ω ≠ ∞ := by
    filter_upwards [(ClockRoot.original (input h).1 T).2.1] with ω hw
    apply Conv.integrand_clock hv ha'
    rw [mul_one]
    exact hw
  refine (projected_moment ha' (Conv.integrand_pred hv T 1) hf j A hA.1).trans
    (mul_le_mul_right ((lintegral_mono (split_clock ha.lower hv he hA)).trans ?_) _)
  rw [lintegral_add_left ((partRoot_meas hv T a _).const_mul (heatRadius T)),
    lintegral_const_mul' _ _ (ClockRoot.radius_fin T),lintegral_const_mul' _ _ he]
  refine add_le_add (mul_le_mul_right ((restricted_amplitude h hb T (outside r)).trans ?_) _)
    (mul_le_mul_right (le_trans le_add_self (field_moments h hb T)) _)
  exact mul_le_mul_left (ENNReal.rpow_le_rpow hz (RootAux.exponents ha).1.le) _

/-- A finite net of full-plane atoms includes the initial boundary t=0,
    even if the starting measure is singular. -/
theorem finite_atoms (T : ℕ) (r e : ℝ) (he : 0 < e) :
    ∃ (U : Submodule ℝ Conv.Space) (_ : FiniteDimensional ℝ U),
      small T Uᗮ.starProjection r (ENNReal.ofReal e) := by
  let K := (Icc (0:ℝ≥0) T) ×ˢ Icc (-r) r
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨s,_,hf,hs⟩ := (hk.image (Conv.continuous_atom T)).finite_cover_balls he
  let U := Submodule.span ℝ s
  have hu : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ hf
  refine ⟨U,hu,fun x => ?_,?_⟩
  · rw [← ofReal_norm,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (Submodule.norm_starProjection_apply_le _ _)
  intro t ht x hx
  have hi : Conv.atom T t x ∈ (Function.uncurry (Conv.atom T)) '' K :=
    ⟨(t,x),⟨⟨bot_le,ht⟩,abs_le.mp hx⟩,rfl⟩
  obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (hs hi)
  have hz : Uᗮ.starProjection y = 0 := by
    rw [Submodule.starProjection_orthogonal_val,Submodule.starProjection_eq_self_iff.mpr
      (show y ∈ U from Submodule.subset_span hy),sub_self]
  have hle := Uᗮ.norm_starProjection_apply_le (Conv.atom T t x - y)
  rw [map_sub,hz,sub_zero,← dist_eq_norm] at hle
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hle.trans (Metric.mem_ball.mp hy').le)

end Group02.RegDensity
