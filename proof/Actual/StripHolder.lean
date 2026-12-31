import Actual.StripMean
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}

theorem product_powers (P : Measure Ω) {x y : Ω → ℝ≥0∞} (hx : Measurable x) (hy : Measurable y)
    {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (he : p + q = 1) :
    (∫⁻ z, x z ^ p * y z ^ q ∂P) ≤ (∫⁻ z, x z ∂P)^p * (∫⁻ z, y z ∂P)^q := by
  rcases hq.eq_or_lt with hq|hq
  · subst q
    simp at he
    simp [he]
  have hh : (p⁻¹).HolderConjugate q⁻¹ := Real.holderConjugate_iff.mpr
    ⟨(one_lt_inv₀ hp).mpr (by linarith),by simpa using he⟩
  simpa only [Pi.mul_apply,← ENNReal.rpow_mul,mul_inv_cancel₀ hp.ne',mul_inv_cancel₀ hq.ne',
    ENNReal.rpow_one,one_div,inv_inv] using ENNReal.lintegral_mul_le_Lp_mul_Lq P hh
      (hx.pow_const p).aemeasurable (hy.pow_const q).aemeasurable

theorem prob_powers [IsProbabilityMeasure P] {x y : Ω → ℝ≥0∞} (hx : Measurable x) (hy : Measurable y)
    {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (he : p + q ≤ 1) :
    (∫⁻ z, x z ^ p * y z ^ q ∂P) ≤ (∫⁻ z, x z ∂P)^p * (∫⁻ z, y z ∂P)^q := by
  have hr : 0 < 1-q := by linarith
  have hh := product_powers P (hx.pow_const (p/(1-q))) hy hr hq (by ring)
  simp only [← ENNReal.rpow_mul,div_mul_cancel₀ p hr.ne'] at hh
  refine hh.trans (mul_le_mul_left ?_ _)
  have hu := ENNReal.rpow_le_rpow (prob_power (P:=P) (div_pos hp hr)
    ((div_le_one hr).mpr (by linarith)) hx) hr.le
  rwa [← ENNReal.rpow_mul,div_mul_cancel₀ p hr.ne'] at hu

def coef (b : Scheme a) (γ : ℝ) (k : ℕ) (v : Paths.Field Ω) : Conditional.Field Ω :=
  fun ω z => coefficient b γ k z.2 (v z.1.toNNReal ω z.2)

theorem coef_fin (b : Scheme a) (γ : ℝ) (k : ℕ) (y : ℝ) (r : ℝ≥0) :
    coefficient b γ k y r ≠ ∞ := by
  classical
  unfold Conditional.coefficient
  split
  · cases b with
    | power => exact ENNReal.ofReal_ne_top
    | regularized ξ hξ A _ _ _ => by_cases hy : y ∈ A <;> simp [hy]
  · simp

theorem coef_meas (hp : Paths.PredictableField F.predictable v) (b : Scheme a) (γ : ℝ) (k : ℕ) :
    Measurable (Function.uncurry (coef b γ k v)) := by
  have hm := (clip_meas b γ k measurable_snd.snd (SHEClosed.Weighted.field_measurable F hp)).ennreal_ofReal
  simp only [ENNReal.ofReal_toReal (coef_fin _ _ _ _ _)] at hm
  exact hm

omit m in
theorem coef_le (b : Scheme a) (h : Admissible a γ) (k : ℕ) (v : Paths.Field Ω) (ω : Ω) (z : Plane) :
    coef b γ k v ω z ≤ (V v ω z)^γ := by
  have hh := ENNReal.ofReal_le_ofReal (clip_le b h.pos h.sub.le k z.2 (v z.1.toNNReal ω z.2))
  rwa [ENNReal.ofReal_toReal (coef_fin _ _ _ _ _),← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _)
    h.pos.le] at hh

def expL (a γ : ℝ) := (2-a*γ)/a
def expH (a γ : ℝ) := 2*(a*γ-1)/a

theorem exponents (h : Admissible a γ) :
    0 < expL a γ ∧ 0 ≤ expH a γ ∧ expL a γ + expH a γ = γ ∧ expH a γ < 1 := by
  have ha := zero_lt_one.trans h.lower
  have hp : 0 < 2-a*γ := sub_pos.mpr ((mul_lt_of_lt_one_right ha h.sub).trans_le h.upper)
  have hq : 0 ≤ a*γ-1 := sub_nonneg.mpr (by rw [mul_comm]; exact h.low)
  have he : expL a γ + expH a γ = γ := by unfold expL expH; field_simp; ring
  have hl := div_pos hp ha
  exact ⟨hl,div_nonneg (by positivity) ha.le,he,by linarith [show 0 < expL a γ from hl,h.sub]⟩

theorem path_interp (ν : Measure Plane) (S : Set Plane) (b : Scheme a) (h : Admissible a γ)
    (k : ℕ) (hp : Paths.PredictableField F.predictable v) (ω : Ω) :
    normP (ν.restrict S) a (coef b γ k v) ω ≤
      mass (ν.restrict S) (V v) ω ^ expL a γ * normP ν 2 (V v) ω ^ expH a γ := by
  have ha := zero_lt_one.trans h.lower
  have hl : 0 < 2-a*γ := sub_pos.mpr ((mul_lt_of_lt_one_right ha h.sub).trans_le h.upper)
  have hh : 0 ≤ a*γ-1 := sub_nonneg.mpr (by rw [mul_comm]; exact h.low)
  have hm : Measurable (V v ω) := (V_meas hp).comp (f:=fun z => (ω,z)) (measurable_const.prodMk measurable_id)
  have hi := product_powers (ν.restrict S) hm (hm.pow_const (2:ℝ)) hl hh (by ring)
  have h1 : (∫⁻ z in S, (coef b γ k v ω z)^a ∂ν) ≤
      (∫⁻ z in S, V v ω z ∂ν)^(2-a*γ) * (∫⁻ z, (V v ω z)^(2:ℝ) ∂ν)^(a*γ-1) := by
    refine le_trans ?_ (hi.trans (mul_le_mul_right (ENNReal.rpow_le_rpow
      (lintegral_mono' Measure.restrict_le_self le_rfl) hh) _))
    apply lintegral_mono
    intro z
    dsimp only
    refine (ENNReal.rpow_le_rpow (coef_le b h k v ω z) ha.le).trans_eq ?_
    rw [← ENNReal.rpow_mul,← ENNReal.rpow_mul,
      ← ENNReal.rpow_add_of_nonneg _ _ hl.le (mul_nonneg (by norm_num) hh)]
    ring_nf
  apply (ENNReal.rpow_le_rpow h1 (by positivity : 0 ≤ 1/a)).trans_eq
  unfold normP mass expH expL
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← ENNReal.rpow_mul,← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  ring_nf

theorem expectation_interp [IsProbabilityMeasure P] (ν : Measure Plane) [SFinite ν]
    (S : Set Plane) (b : Scheme a) (h : Admissible a γ) (k : ℕ)
    (hp : Paths.PredictableField F.predictable v) :
    (∫⁻ ω, normP (ν.restrict S) a (coef b γ k v) ω ∂P) ≤
      (∫⁻ ω, mass (ν.restrict S) (V v) ω ∂P) ^ expL a γ *
      (∫⁻ ω, normP ν 2 (V v) ω ∂P) ^ expH a γ := by
  have hm : Measurable (mass (ν.restrict S) (V v)) := (V_meas hp).lintegral_prod_right
  have hn : Measurable (normP ν 2 (V v)) :=
    ((V_meas hp).pow_const (2:ℝ)).lintegral_prod_right'.pow_const (1/(2:ℝ))
  obtain ⟨hl,hh,he,_⟩ := exponents h
  exact (lintegral_mono (path_interp ν S b h k hp)).trans (prob_powers hm hn hl hh (he.le.trans h.sub.le))

end SHEClosed.Actual.Tight
