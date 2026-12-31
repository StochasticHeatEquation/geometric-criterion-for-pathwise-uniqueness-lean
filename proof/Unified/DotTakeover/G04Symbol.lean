import Unified.Compensator

/-! One-sided truncation for the stopped dual, with no upper mark cutoff.
The branch parameter is j, not the index of the forward driver. -/
open Real MeasureTheory Set Unified.Stable
open scoped ENNReal
noncomputable section
namespace G04.Dual

def rem (u : ℝ) := exp (-u) - 1 + u
def loss (z : ℝ) := 1 - exp (-z)

theorem rem_nonneg (u : ℝ) : 0 ≤ rem u := by
  unfold rem
  linarith [Real.add_one_le_exp (-u)]

theorem rem_le {u q : ℝ} (hu : 0 ≤ u) (hq : 1 < q) (hq' : q ≤ 2) :
    rem u ≤ u ^ q := by
  rcases hu.eq_or_lt with rfl | hp
  · simp [rem, Real.zero_rpow (zero_lt_one.trans hq).ne']
  rcases le_total u 1 with h | h
  · have h1 : exp (-u) * (1 + u) ≤ 1 := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one, add_comm]
      exact Real.add_one_le_exp _
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_ge hp h hq')
    rw [Real.rpow_two]
    unfold rem
    nlinarith [mul_nonneg hp.le (rem_nonneg u |>.trans_eq (show rem u = exp (-u)-1+u from rfl))]
  · refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h hq.le)
    rw [Real.rpow_one]
    unfold rem
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp.le)]

theorem mark_power (a : Index) {q ε : ℝ} (he : 0 < ε) (hq : a.val < q) :
    IntegrableOn (fun z : ℝ => z ^ q) (Iio ε) (marks a) ∧
    (∫ z in Iio ε, z ^ q ∂marks a) =
      coefficient a / (q - a.val) * ε ^ (q - a.val) := by
  have eq : (marks a).restrict (Iio ε) = (marks a).restrict (Ioo 0 ε) := by
    rw [marks, restrict_withDensity measurableSet_Iio, restrict_withDensity measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Iio, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left Ioo_subset_Ioi_self, inter_comm, Ioi_inter_Iio]
  rw [IntegrableOn, eq]
  refine ⟨(small_moment_iff a q he).2 hq,?_⟩
  rw [marks, restrict_withDensity measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_self_of_subset_left Ioo_subset_Ioi_self,
    integral_withDensity_eq_integral_toReal_smul (measurable_density a).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ z in Ioo 0 ε, coefficient a * z ^ (-1 - a.val + q) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro z hz
      dsimp only
      rw [ENNReal.toReal_ofReal (density_pos a hz.1).le, smul_eq_mul, density,
        Real.rpow_add hz.1, mul_assoc]
    _ = _ := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le he.le, integral_rpow (.inl (by linarith)),
        show -1 - a.val + q + 1 = q - a.val by ring, Real.zero_rpow (sub_pos.mpr hq).ne']
      ring

theorem positive_marks (a : Index) : 0 < marks a (Ici 1) := by
  rw [marks, withDensity_apply _ measurableSet_Ici,
    lintegral_pos_iff_support (measurable_density a).ennreal_ofReal,
    Measure.restrict_apply' measurableSet_Ici, Measure.restrict_apply' measurableSet_Ioi]
  refine lt_of_lt_of_le (show 0 < volume (Ioo (1:ℝ) 2) by
    rw [Real.volume_Ioo]; norm_num) (measure_mono ?_)
  intro z hz
  have hz' := zero_lt_one.trans hz.1
  exact ⟨⟨(ENNReal.ofReal_pos.mpr (density_pos a hz')).ne',hz.1.le⟩,hz'⟩

inductive Branch
  | linear
  | stable (a : Index)

namespace Branch

def index : Branch → ℝ
  | linear => 1
  | stable a => a.val

def rate : Branch → ℝ → Measure ℝ
  | linear, _ => 0
  | stable a, ε => (marks a).restrict (Ici ε)

def drift : Branch → ℝ → ℝ
  | linear, _ => 1
  | stable a, ε => ∫ z in Ici ε, z ∂marks a

def symbol : Branch → ℝ → ℝ → ℝ
  | linear, _, x => x
  | stable a, ε, x => ∫ z in Ici ε, rem (x*z) ∂marks a

def gapConst : Branch → ℝ → ℝ
  | linear, _ => 0
  | stable a, q => coefficient a / (q - a.val)

theorem gap (b : Branch) {ε q x : ℝ} (he : 0 < ε) (hq : b.index < q)
    (hq' : q ≤ 2) (hx : 0 ≤ x) :
    0 ≤ x ^ b.index - b.symbol ε x ∧
    x ^ b.index - b.symbol ε x ≤ b.gapConst q * ε ^ (q - b.index) * x ^ q := by
  cases b with
  | linear => simp [index, symbol, gapConst]
  | stable a =>
    change a.val < q at hq
    have hp := mark_power a he hq
    have hi : Integrable (fun z => rem (x*z)) (marks a) := (laplace_compensator a hx).1
    have eq := integral_add_compl measurableSet_Ici hi (s := Ici ε)
    rw [compl_Ici] at eq
    have full : (∫ z, rem (x*z) ∂marks a) = x ^ a.val := (laplace_compensator a hx).2
    change 0 ≤ x ^ a.val - (∫ z in Ici ε, rem (x*z) ∂marks a) ∧
      x ^ a.val - (∫ z in Ici ε, rem (x*z) ∂marks a) ≤ coefficient a / (q - a.val) *
        ε ^ (q - a.val) * x ^ q
    rw [← full, ← eq, add_sub_cancel_left, ← hp.2, ← integral_mul_const]
    refine ⟨integral_nonneg fun z => rem_nonneg _, integral_mono_ae hi.restrict
      (hp.1.mul_const _) ?_⟩
    have ha : ∀ᵐ z ∂marks a, 0 < z := by
      rw [ae_iff]
      simpa only [not_lt, ← Set.Iic_def] using marks_nonpositive a
    filter_upwards [ae_restrict_of_ae ha] with z hz
    simpa only [Real.mul_rpow hx hz.le, mul_comm (x ^ q)] using
      rem_le (mul_nonneg hx hz.le) (a.property.1.trans hq) hq'

theorem rate_finite (b : Branch) {ε : ℝ} (he : 0 < ε) :
    IsFiniteMeasure (b.rate ε) := by
  cases b with
  | linear => simp only [rate]; infer_instance
  | stable a =>
    have hi := ((large_moment_iff a 0 (half_pos he)).2
      (zero_lt_one.trans a.property.1)).mono_set (Ici_subset_Ioi.mpr (half_lt_self he))
    have h : Integrable (fun _ => (1 : ℝ)) ((stable a).rate ε) := by
      simpa [IntegrableOn, rate] using hi
    exact (integrable_const_iff.mp h).resolve_left one_ne_zero

theorem first (b : Branch) {ε : ℝ} (he : 0 < ε) :
    Integrable (fun z : ℝ => z) (b.rate ε) ∧ (∫ z, z ∂b.rate ε) ≤ b.drift ε := by
  cases b with
  | linear => simp [rate, drift]
  | stable a =>
    exact ⟨(large_first a (half_pos he)).mono_set
      (Ici_subset_Ioi.mpr (half_lt_self he)),le_rfl⟩

theorem drift_nonneg (b : Branch) {ε : ℝ} (he : 0 < ε) : 0 ≤ b.drift ε := by
  cases b with
  | linear => exact zero_le_one
  | stable a =>
    exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ici).mono fun _ h =>
      he.le.trans h)

theorem loss_identity (b : Branch) {ε : ℝ} (he : 0 < ε) :
    Integrable loss (b.rate ε) ∧
    b.drift ε - (∫ z, loss z ∂b.rate ε) = b.symbol ε 1 := by
  cases b with
  | linear => simp [rate,drift,symbol]
  | stable a =>
    have hi : Integrable rem ((stable a).rate ε) := by
      have h : Integrable (fun z => rem (1*z)) (marks a) :=
        (laplace_compensator a zero_le_one).1
      simp only [one_mul] at h
      exact h.restrict
    have hz := (first (stable a) he).1
    have eq : loss = fun z => z - rem z := by
      funext z
      unfold loss rem
      ring
    rw [eq]
    refine ⟨hz.sub hi, ?_⟩
    rw [integral_sub hz hi, symbol]
    simp only [one_mul,drift,rate,sub_sub_cancel]

theorem floor_pos (b : Branch) : 0 < b.symbol 1 1 := by
  cases b with
  | linear => exact zero_lt_one
  | stable a =>
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (f:=fun z => rem (1*z)) (ae_of_all _ fun z => rem_nonneg _)
      (laplace_compensator a zero_le_one).1.integrableOn).mpr
    refine lt_of_lt_of_le (positive_marks a) (measure_mono ?_)
    intro z hz
    refine ⟨?_,hz⟩
    change rem (1*z) ≠ 0
    unfold rem
    have h : 1 ≤ z := hz
    rw [one_mul]
    exact ne_of_gt (by linarith [Real.exp_pos (-z)])

theorem floor_le (b : Branch) {ε : ℝ} (he : ε ≤ 1) :
    b.symbol 1 1 ≤ b.symbol ε 1 := by
  cases b with
  | linear => exact le_rfl
  | stable a =>
    exact setIntegral_mono_set (f:=fun z => rem (1*z))
      (laplace_compensator a zero_le_one).1.integrableOn
      (ae_of_all _ fun _ => rem_nonneg _)
      (ae_of_all _ fun _ hz => he.trans hz)

end Branch
end G04.Dual
#print axioms G04.Dual.Branch.gap
#print axioms G04.Dual.Branch.floor_pos
#print axioms G04.Dual.Branch.loss_identity
