import ShortScalarV8

noncomputable section
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
open SHEClosed.Conditional (Scheme)
namespace Unified.Local16.ShortV8
open ClockRoot ShortInput05 HeatStart
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
  {a γ q D x : ℝ} {δ : ℝ≥0} {L : Driver P F a} {c : Scheme a}

def prefactor (a γ q : ℝ) : ℝ≥0∞ :=
  noiseConstant a q * (2 * rate a γ (squareConstant a (a*γ)))^(q/a)

def bound (a γ q : ℝ) (δ : ℝ≥0) : ℝ≥0∞ :=
  prefactor a γ q * (δ:ℝ≥0∞) ^ (θ (a*γ) * (q/a))

def constant (a γ q : ℝ) : ℝ≥0∞ := (prefactor a γ q)^(1/q)

theorem q_pos (had : RootAux.Admissible a γ) (hj : a*γ < q) : 0 < q :=
  (mul_pos (zero_lt_one.trans had.lower) had.pos).trans hj

theorem den_power (had : RootAux.Admissible a γ) (m : ℝ≥0∞) :
    1 + m^(a*γ) ≤ 2 * (1+m)^a := by
  have ha := zero_lt_one.trans had.lower
  have h1 : (1 : ℝ≥0∞) ≤ 1 + m := le_self_add
  have hm : m ≤ 1 + m := le_add_self
  rw [two_mul]
  refine add_le_add ?_ ((ENNReal.rpow_le_rpow hm (mul_pos ha had.pos).le).trans
    (ENNReal.rpow_le_rpow_of_exponent_le h1 (mul_lt_of_lt_one_right ha had.sub).le))
  simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow h1 ha.le

theorem prefactor_finite (had : RootAux.Admissible a γ) (hj : a*γ < q) :
    prefactor a γ q ≠ ∞ := by
  have ha := zero_lt_one.trans had.lower
  have hk := finite_rate had.pos.le had.sub
    ((mul_lt_of_lt_one_right ha had.sub).trans_le had.upper)
    (square_finite (mul_pos ha had.pos).le a)
  exact ENNReal.mul_ne_top (noise_finite a q)
    (ENNReal.rpow_ne_top_of_nonneg (div_pos (q_pos had hj) ha).le
      (ENNReal.mul_ne_top (by norm_num) hk))

theorem constant_finite (had : RootAux.Admissible a γ) (hj : a*γ < q) :
    constant a γ q ≠ ∞ :=
  ENNReal.rpow_ne_top_of_nonneg (one_div_pos.mpr (q_pos had hj)).le (prefactor_finite had hj)

theorem bound_finite (had : RootAux.Admissible a γ) (hj : a*γ < q) (δ : ℝ≥0) :
    bound a γ q δ ≠ ∞ := by
  have h : a*γ ≤ 2 := by rw [mul_comm]; exact had.high
  have ht : 0 ≤ θ (a*γ) := by unfold θ; linarith
  exact ENNReal.mul_ne_top (prefactor_finite had hj)
    (ENNReal.rpow_ne_top_of_nonneg (mul_nonneg ht
      (div_pos (q_pos had hj) (zero_lt_one.trans had.lower)).le) ENNReal.coe_ne_top)

theorem root_bound {M : ℝ≥0∞} (had : RootAux.Admissible a γ) (hj : a*γ < q)
    (hm : M ≤ bound a γ q δ) :
    M^(1/q) ≤ constant a γ q * (δ:ℝ≥0∞)^((1-a*γ/2)/a) := by
  have hq := q_pos had hj
  have h0 := (one_div_pos.mpr hq).le
  refine (ENNReal.rpow_le_rpow hm h0).trans_eq ?_
  have he : θ (a*γ) * (q/a) * (1/q) = (1-a*γ/2)/a := by
    have ha := (zero_lt_one.trans had.lower).ne'
    unfold θ
    field_simp
  rw [bound,ENNReal.mul_rpow_of_nonneg _ _ h0,← ENNReal.rpow_mul,he,constant]

omit [IsProbabilityMeasure P] in
/-- Cancellation is performed only against the finite positive denominator.
    No positivity assumption is made on the initial mass. -/
theorem normalize (had : RootAux.Admissible a γ) (hj : a*γ < q)
    {mass₀ : ℝ≥0∞} (hm : mass₀ ≠ ∞) {V : Ω → ℝ≥0∞} {E : ℝ≥0∞}
    (hv : (∫⁻ ω, V ω ^ q ∂P) ≤ noiseConstant a q * E ^ (q/a))
    (he : E ≤ (δ:ℝ≥0∞)^θ (a*γ) * rate a γ (squareConstant a (a*γ)) * (1+mass₀^(a*γ))) :
    (∫⁻ ω, (V ω / (1+mass₀)) ^ q ∂P) ≤ bound a γ q δ := by
  let d := 1+mass₀
  let k := rate a γ (squareConstant a (a*γ))
  let e := (δ:ℝ≥0∞)^θ (a*γ)
  have hd0 : d ≠ 0 := (zero_lt_one.trans_le (show (1:ℝ≥0∞) ≤ d from le_self_add)).ne'
  have hd : d ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,hm⟩
  have hq := q_pos had hj
  have ha := zero_lt_one.trans had.lower
  have hqa := (div_pos hq ha).le
  change E ≤ e*k*(1+mass₀^(a*γ)) at he
  have hE : E ≤ (2*k) * e * d^a := by
    refine he.trans ((mul_le_mul_right (den_power had mass₀) (e*k)).trans_eq ?_)
    unfold d
    ac_rfl
  have hid : (d⁻¹)^q ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq.le (ENNReal.inv_ne_top.mpr hd0)
  change (∫⁻ ω, (V ω / d) ^ q ∂P) ≤ _
  simp_rw [div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  rw [lintegral_mul_const' _ _ hid]
  have hv' := hv.trans (mul_le_mul_right (ENNReal.rpow_le_rpow hE hqa) (noiseConstant a q))
  refine (mul_le_mul_left hv' ((d⁻¹)^q)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hqa,ENNReal.mul_rpow_of_nonneg (2*k) e hqa,
    ← ENNReal.rpow_mul d,mul_div_cancel₀ q ha.ne']
  have hcancel : d^q * (d⁻¹)^q = 1 := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le,ENNReal.mul_inv_cancel hd0 hd,ENNReal.one_rpow]
  calc
    _ = noiseConstant a q * (2*k)^(q/a) * e^(q/a) * (d^q * (d⁻¹)^q) := by ac_rfl
    _ = bound a γ q δ := by rw [hcancel,mul_one,bound,prefactor]; unfold e; rw [← ENNReal.rpow_mul]

variable [F.IsComplete P] [F.IsRightContinuous]

theorem deterministic_moment (h : SchemePath L c γ μ X u) (hδ : 0 < δ) (hu : δ ≤ 1)
    (hD : 1+(δ:ℝ) ≤ D) (hd : D ≤ 128) (x : ℝ) (hj : a*γ < q) (hqa : q < a) :
    (∫⁻ ω, normedPeak δ D x μ (fun s => X s ω) ^ q ∂P) ≤ bound a γ q δ := by
  have had := path_range h
  have hq : 1 ≤ q := had.low.trans (by rw [mul_comm]; exact hj.le)
  exact normalize (δ:=δ) (mass₀:=ENNReal.ofReal (evolve μ D x))
    (V:=fun ω => oscillation δ D x μ (fun s => X s ω)) had hj ENNReal.ofReal_ne_top (raw_moment h hδ hu hD hd x hq hqa)
    (short_regularized_clock h hδ hu hD hd x).2

theorem deterministic_short (h : SchemePath L c γ μ X u) (hδ : 0 < δ) (hu : δ ≤ 1)
    (hD : 1+(δ:ℝ) ≤ D) (hd : D ≤ 128) (x : ℝ) (hj : a*γ < q) (hqa : q < a) :
    constant a γ q ≠ ∞ ∧
    (∫⁻ ω, normedPeak δ D x μ (fun s => X s ω) ^ q ∂P)^(1/q) ≤
      constant a γ q * (δ:ℝ≥0∞)^((1-a*γ/2)/a) :=
  ⟨constant_finite (path_range h) hj,root_bound (path_range h) hj
    (deterministic_moment h hδ hu hD hd x hj hqa)⟩

end Unified.Local16.ShortV8
