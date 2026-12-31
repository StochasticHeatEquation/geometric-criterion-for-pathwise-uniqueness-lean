import Unified.VisitPair.Physical

/- Deterministic-time projections of the actual nonnegative mass martingale. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
namespace Unified.VisitPair
open Local16

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω} {z : ℝ}
  {s t : ℝ≥0} {B : Set ℝ} {A E : Set Ω}

def Q (P : Measure Ω) (X Y : Paths.Process Ω) (z : ℝ) := Bias.law P (ratio X Y z) 2
def exceed (X Y : Paths.Process Ω) (a : ℝ) :=
  {ω | ∃ v : ℝ≥0, v ≤ 2 ∧ a < M X Y v ω}
def kept (A : Set Ω) (X Y : Paths.Process Ω) (s : ℝ≥0) (w : ℝ) :=
  A ∩ {ω | M X Y s ω ≤ w}

omit [IsProbabilityMeasure P] in
theorem Pair.density (p : Pair P F X Y z) : Martingale (ratio X Y z) F P := by
  have h := p.mart.smul (z⁻¹)
  convert h using 1
  funext t ω
  change M X Y t ω / z = z⁻¹ * M X Y t ω
  rw [div_eq_inv_mul]

theorem Pair.prob (p : Pair P F X Y z) (hz : 0 < z) : IsProbabilityMeasure (Q P X Y z) := by
  apply Bias.probability p.density (ratio_nonneg p.ord hz)
  filter_upwards [p.init] with ω h
  change M X Y 0 ω / z = 1
  rw [h,div_self hz.ne']

/-- The convention at zero M is Lean's real division by zero. -/
theorem project_ball (p : Pair P F X Y z) (hz : 0 < z) (hs : s ≤ 2)
    (ha : MeasurableSet[F s] A) (hb : MeasurableSet B) :
    (∫ ω in A, Z X Y s B ω ∂P) = z * ∫ ω in A, piB X Y s B ω ∂Q P X Y z := by
  have mf : Measurable[F s] (piB X Y s B) :=
    (p.measZ s hb).div (p.mart.1 s).measurable
  rw [Q, real_project p.density (ratio_nonneg p.ord hz) hs ha mf, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae p.ord] with ω h
  change Z X Y s B ω = z * (M X Y s ω / z * (Z X Y s B ω / M X Y s ω))
  by_cases h₀ : M X Y s ω = 0
  · have l : 0 ≤ Z X Y s B ω ∧ Z X Y s B ω ≤ M X Y s ω := diff_bounds (h s) B
    have h₁ : Z X Y s B ω = 0 := le_antisymm (l.2.trans_eq h₀) l.1
    simp [h₁]
  · field_simp

theorem project_mass (p : Pair P F X Y z) (hz : 0 < z) (hs : s ≤ 2)
    (ha : MeasurableSet[F s] A) :
    (∫ ω in A, M X Y s ω ∂P) = z * (Q P X Y z).real A := by
  have h := real_project p.density (ratio_nonneg p.ord hz) hs ha
    (measurable_const (a := (1:ℝ)))
  rw [setIntegral_const, smul_eq_mul, mul_one] at h
  rw [Q,h,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  change M X Y s ω = z * (M X Y s ω / z * 1)
  rw [mul_one,mul_div_cancel₀ _ hz.ne']

theorem project_tail (p : Pair P F X Y z) (hz : 0 < z)
    (hs : s ≤ 2) (w : ℝ) :
    (∫ ω in {ω | w < M X Y s ω}, M X Y s ω ∂P) ≤
      z * (Q P X Y z).real (exceed X Y w) := by
  let _ := p.prob hz
  rw [project_mass p hz hs (measurableSet_lt measurable_const (p.mart.1 s).measurable)]
  exact mul_le_mul_of_nonneg_left (measureReal_mono (fun ω h => ⟨s,hs,h⟩)) hz.le

omit [IsProbabilityMeasure P] in
theorem kept_meas (p : Pair P F X Y z) (ha : MeasurableSet[F s] A) (w : ℝ) :
    MeasurableSet[F s] (kept A X Y s w) :=
  ha.inter (measurableSet_le (p.mart.1 s).measurable measurable_const)

theorem discard_start (p : Pair P F X Y z) (hz : 0 < z) (hs : s ≤ 2)
    (ha : MeasurableSet[F s] A) (hb : MeasurableSet B) (w : ℝ) :
    (∫ ω in A, Z X Y s B ω ∂P) ≤
      (∫ ω in kept A X Y s w, Z X Y s B ω ∂P) +
      z * (Q P X Y z).real (exceed X Y w) := by
  have hk := F.le s _ (kept_meas p ha w)
  have hu : MeasurableSet {ω | w < M X Y s ω} :=
    measurableSet_lt measurable_const ((p.mart.1 s).measurable.mono (F.le s) le_rfl)
  have ib := p.intZ s hb
  have im := p.mart.integrable s
  refine le_trans ?_ (add_le_add (le_refl _) (project_tail p hz hs w))
  rw [← integral_indicator (F.le s _ ha), ← integral_indicator hk, ← integral_indicator hu,
    ← integral_add (ib.indicator hk) (im.indicator hu)]
  refine integral_mono_ae (ib.indicator (F.le s _ ha))
    ((ib.indicator hk).add (im.indicator hu)) ?_
  filter_upwards [p.ord] with ω ho
  have h : 0 ≤ Z X Y s B ω ∧ Z X Y s B ω ≤ M X Y s ω := diff_bounds (ho s) B
  have hn := h.1.trans h.2
  by_cases hw : M X Y s ω ≤ w
  · by_cases hA : ω ∈ A <;> simp [kept,hA,hw,not_lt.mpr hw]
  · have hw' := lt_of_not_ge hw
    by_cases hA : ω ∈ A
    · simpa [kept,hA,hw,hw'] using h.2
    · simpa [kept,hA,hw,hw'] using hn

def loss (c w e z q₀ q₁ : ℝ) := c*q₀ + q₁ + w*e/z

/-- O is an unnormalized observed subincrement after restart.  The past
event is already included in O.  Both discarded sets are priced under Q. -/
theorem transfer (p : Pair P F X Y z) (hz : 0 < z) (hs : s ≤ 2) (ht : t ≤ 2)
    (ha : MeasurableSet[F s] A) (he : MeasurableSet[F t] E)
    (hb : MeasurableSet B) {D : Set ℝ} (hd : MeasurableSet D)
    {c w e b : ℝ} (hc : 0 ≤ c) {O : Ω → ℝ}
    (hn : ∀ᵐ ω ∂P, 0 ≤ O ω)
    (lower : c * (∫ ω in kept A X Y s w, Z X Y s B ω ∂P) - w*e ≤ ∫ ω, O ω ∂P)
    (upper : ∀ᵐ ω ∂P, O ω ≤ E.indicator (Z X Y t D) ω +
      {ω | b < M X Y t ω}.indicator (M X Y t) ω) :
    c * (∫ ω in A, piB X Y s B ω ∂Q P X Y z) -
      loss c w e z ((Q P X Y z).real (exceed X Y w))
        ((Q P X Y z).real (exceed X Y b)) ≤
      ∫ ω in E, piB X Y t D ω ∂Q P X Y z := by
  have h₀ := discard_start p hz hs ha hb w
  have h₁ : (∫ ω, O ω ∂P) ≤
      (∫ ω in E, Z X Y t D ω ∂P) + z * (Q P X Y z).real (exceed X Y b) := by
    have hu : MeasurableSet {ω | b < M X Y t ω} :=
      measurableSet_lt measurable_const ((p.mart.1 t).measurable.mono (F.le t) le_rfl)
    have hE := F.le t _ he
    have i := (p.intZ t hd).indicator hE
    have j := (p.mart.integrable t).indicator hu
    refine le_trans ?_ (add_le_add (le_refl _) (project_tail p hz ht b))
    rw [← integral_indicator hE, ← integral_indicator hu, ← integral_add i j]
    exact integral_mono_of_nonneg hn (i.add j) upper
  rw [project_ball p hz hs ha hb] at h₀
  rw [project_ball p hz ht he hd] at h₁
  apply le_of_mul_le_mul_left _ hz
  unfold loss
  rw [mul_sub, mul_add, mul_div_cancel₀ _ hz.ne']
  nlinarith only [mul_le_mul_of_nonneg_left h₀ hc, lower, h₁]

end Unified.VisitPair
