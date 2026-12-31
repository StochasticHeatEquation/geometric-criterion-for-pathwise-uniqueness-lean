import Unified.Theory09.Stopping
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Filter Set SheTheorem Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

def weight (h k x y : ℝ) : ℝ := h ^ (-k) * heatKernel h (x-y)

theorem weight_measurable {h : ℝ} (hh : 0 < h) (k x : ℝ) : Measurable (weight h k x) :=
  measurable_const.mul ((continuous_heatKernel hh).measurable.comp (measurable_const.sub measurable_id))

/-- Constants do not depend on the chosen point of the compact window. -/
theorem weight_window {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (R k : ℝ) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ h ∈ Icc a b, ∀ x : ℝ, |x| ≤ R → ∀ y,
      c * heatKernel (a/2) y ≤ weight h k x y ∧ weight h k x y ≤ B := by
  let g := fun h : ℝ => h ^ (-k) * (√(2*π*h))⁻¹
  have hp (h : ℝ) (hh : h ∈ Icc a b) : 0 < h := ha.trans_le hh.1
  have hg : ContinuousOn g (Icc a b) := by
    intro h hh
    have ht := hp h hh
    apply ContinuousAt.continuousWithinAt
    unfold g
    fun_prop (disch := positivity)
  have hgpos (h : ℝ) (hh : h ∈ Icc a b) : 0 < g h := by
    have ht := hp h hh
    unfold g
    positivity
  obtain ⟨l,hl,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hg
  obtain ⟨r,hr,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hg
  have hl' := hgpos l hl
  refine ⟨g l * exp (-(R^2)/a) * √(2*π*(a/2)),g r,by positivity,hgpos r hr,?_⟩
  intro h hh x hx y
  have ht := hp h hh
  rw [weight,heatKernel,ite_eq_left (by positivity : 0 < a/2),heatKernel,ite_eq_left ht,
    ← mul_assoc (h ^ (-k))]
  change _ ≤ g h * _ ∧ g h * _ ≤ g r
  constructor
  · have he : -(R^2)/a + -(y^2)/(2*(a/2)) ≤ -((x-y)^2)/(2*h) := by
      have hxr := pow_le_pow_left₀ (abs_nonneg x) hx 2
      rw [sq_abs] at hxr
      rw [show 2*(a/2) = a by ring, ← add_div]
      refine le_trans (b := -((x-y)^2)/(2*a)) ?_ ?_
      · field_simp
        nlinarith [sq_nonneg (x+y)]
      · rw [neg_div,neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left hh.1 (by norm_num)))
    have hs : √(2*π*(a/2)) ≠ 0 := by positivity
    rw [mul_assoc _ (√(2*π*(a/2))), ← mul_assoc (√(2*π*(a/2))), mul_inv_cancel₀ hs,
      one_mul, mul_assoc, ← exp_add]
    exact mul_le_mul (hmin hh) (exp_le_exp.mpr he) (exp_pos _).le (hgpos h hh).le
  · exact (mul_le_of_le_one_right (hgpos h hh).le (exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans (hmax hh)

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} {u : Paths.Field Ω} {X : Paths.Process Ω}
    {α : ℝ} {μ : FiniteMeasure ℝ} {a j : ℝ} {σ : Ω → WithTop ℝ≥0}

def preState (X : Paths.Process Ω) (p : Ω × ℝ) : FiniteMeasure ℝ :=
  Function.leftLim (fun t => X t p.1) p.2.toNNReal

def weightedMass (u : Paths.Field Ω) (w : ℝ → ℝ) (p : Ω × ℝ) : ℝ :=
  ∫ y, w y * leftField u p y

theorem weightedMass_measurable (hu : Paths.PredictableField F.predictable u)
    {w : ℝ → ℝ} (hw : Measurable w) : Measurable (weightedMass u w) :=
  (((hw.comp measurable_snd).mul (measurable_leftField hu)).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable

theorem stopped_left (h : Paths.PathData P F α μ X u) (σ : Ω → WithTop ℝ≥0) :
    ∀ᵐ p ∂stopped P σ, ∀ w : ℝ → ℝ, weightedMass u w p =
      ∫ y, w y ∂(preState X p : Measure ℝ) := by
  apply ae_restrict_of_ae
  filter_upwards [h.leftDensity] with p hp
  intro w
  have hu : Measurable (u p.2.toNNReal p.1) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := h.predictable
    exact hm.comp ((measurable_const (a := (p.2.toNNReal,p.1))).prodMk measurable_id)
  rw [preState,hp,Paths.densityMeasure,integral_withDensity_eq_integral_smul hu]
  simp only [weightedMass,leftField,NNReal.smul_def,smul_eq_mul,mul_comm]

theorem stopped_state [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    (h : Paths.PathData P F α μ X u) (ha : 0 < a) (j : ℝ) (n : ℕ) (T t : ℝ≥0) :
    ∀ᵐ p ∂stopped P (shapeStop X u a j n T t),
      ((preState X p).mass : ℝ) ≤ n ∧ 1/(n:ℝ) ≤ anchor a (preState X p) := by
  have he := shapeStop_time h ha j n T t
  have hf := Measure.quasiMeasurePreserving_fst (μ := P) (ν := volume.restrict (Ioi (0:ℝ)))
  have hg := Measure.quasiMeasurePreserving_snd (μ := P) (ν := volume.restrict (Ioi (0:ℝ)))
  unfold stopped
  filter_upwards [ae_restrict_mem (cut_measurable he),ae_restrict_of_ae (hf.ae h.cadlag),
    ae_restrict_of_ae (hg.ae (ae_restrict_mem measurableSet_Ioi))] with p hp hc hs
  have hs' := Real.toNNReal_pos.mpr (show 0 < p.2 from hs)
  simp only [shapeStop,le_min_iff,WithTop.coe_le_coe] at hp
  exact ⟨Clock.left_mass_le hc hs' hp.2.1,anchor_left hc ha hs' hp.2.2.1⟩


def fraction (u : Paths.Field Ω) (w : ℝ → ℝ) (p : (Ω × ℝ) × ℝ) : ℝ :=
  w p.2 / weightedMass u w p.1

theorem fraction_measurable (hu : Paths.PredictableField F.predictable u)
    {w : ℝ → ℝ} (hw : Measurable w) : Measurable (fraction u w) :=
  (hw.comp measurable_snd).div ((weightedMass_measurable hu hw).comp measurable_fst)

theorem weight_nonneg {h : ℝ} (hh : 0 < h) (k x y : ℝ) : 0 ≤ weight h k x y :=
  mul_nonneg (rpow_nonneg hh.le _) (heatKernel_nonneg _ _)

theorem stopped_window [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    (H : Paths.PathData P F α μ X u) (ha : 0 < a) {b : ℝ} (hab : a ≤ b)
    (j R k : ℝ) {n : ℕ} (hn : 0 < n) (T t : ℝ≥0) :
    ∃ d B : ℝ, 0 < d ∧ 0 < B ∧
      ∀ᵐ p ∂stopped P (shapeStop X u a j n T t), ∀ h ∈ Icc a b, ∀ x : ℝ, |x| ≤ R →
        weightedMass u (weight h k x) p ∈ Icc d (B*n) ∧
        ∀ y : ℝ, fraction u (weight h k x) (p,y) ∈ Icc 0 (B/d) := by
  obtain ⟨c,B,hc,hB,hw⟩ := weight_window ha hab R k
  let d := c * (1/(n:ℝ))
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,B,hd,hB,?_⟩
  filter_upwards [stopped_state H ha j n T t,stopped_left H _] with p hp he
  intro h hh x hx
  have ht := ha.trans_le hh.1
  have hbw (y : ℝ) : ‖weight h k x y‖ ≤ B := by
    rw [Real.norm_of_nonneg (weight_nonneg ht _ _ _)]
    exact (hw h hh x hx y).2
  have hlo : d ≤ weightedMass u (weight h k x) p := by
    rw [he]
    refine (mul_le_mul_of_nonneg_left hp.2 hc.le).trans ?_
    rw [anchor,← integral_const_mul]
    have ht' : 0 < a/2 := by positivity
    have hi : Integrable (heatKernel (a/2)) (preState X p : Measure ℝ) := by
      apply Integrable.of_bound (continuous_heatKernel ht').aestronglyMeasurable (heatKernel (a/2) 0)
      filter_upwards with y
      rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
      exact heatKernel_le_at_zero ht' _
    exact integral_mono (hi.const_mul c)
      (Integrable.of_bound (weight_measurable ht k x).aestronglyMeasurable B (.of_forall hbw))
      (fun y => (hw h hh x hx y).1)
  refine ⟨⟨hlo,?_⟩,fun y => ⟨div_nonneg (weight_nonneg ht k x y) (hd.le.trans hlo),
    div_le_div₀ hB.le (hw h hh x hx y).2 hd hlo⟩⟩
  rw [he]
  exact (le_abs_self _).trans ((Clock.pairing_bound hbw _).trans
    (mul_le_mul_of_nonneg_left hp.1 hB.le))

end Unified.Theory09
