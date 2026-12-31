import Unified.Local16.Overshoot
import Unified.Local16.MassCompensator
import Unified.Local16.Drift

/-! Predictable thresholds for relative log jumps. A nonpositive gap
switches the test off, including equality at a pre-jump level. -/
open MeasureTheory Set Filter Real Unified.Stable Unified.Stable.Laplace Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d w : ℝ}

def exceed (b w r z : ℝ) := if 0 < b ∧ b+w < log (1+r*z) then (1:ℝ) else 0

theorem exceed_rate (a : Index) (b : ℝ) (hw : 0 ≤ w) {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ z, ENNReal.ofReal ((1+z*r)*exceed b w r z) ∂marks a) ≤
      ENNReal.ofReal (exp (-(a.val-1)*w)) *
        ∫⁻ z, ENNReal.ofReal ((1+z*r)*exceed b 0 r z) ∂marks a := by
  by_cases h : 0 < b
  · have he (c : ℝ) (hc : 0 ≤ c) :
        (∫⁻ z, ENNReal.ofReal ((1+z*r)*exceed b c r z) ∂marks a) =
          ENNReal.ofReal (r ^ a.val) * ENNReal.ofReal (logRate a (b+c)) := by
      have hm : MeasurableSet {z : ℝ | b+c < log (1+r*z)} :=
        measurableSet_lt measurable_const (measurable_const.add (measurable_const.mul measurable_id)).log
      rw [← relative_log_rate a (add_pos_of_pos_of_nonneg h hc) hr,← lintegral_indicator hm]
      refine lintegral_congr fun z => ?_
      by_cases hz : b+c < log (1+r*z) <;> simp [exceed,h,hz,mul_comm z r]
    rw [he _ hw,he 0 le_rfl,add_zero,mul_left_comm,← ENNReal.ofReal_mul (exp_pos _).le]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (logRate_decay a h hw)) _
  · simp [exceed,h]

def jumpTest (R : Ω → ℝ≥0 → ℝ → ℝ) (B : ℝ≥0 × Ω → ℝ) (w : ℝ) (x : Ω × Point) :=
  exceed (B (x.2.1,x.1)) w (R x.1 x.2.1 x.2.2.1) x.2.2.2

variable {B : ℝ≥0 × Ω → ℝ}

theorem jumpTest_pred (ha : MeasurableSet A) (hx : JumpEquation D (shifted A ξ γ) μ X u)
    (hy : JumpEquation D (shifted A ξ γ) ν Y v) (hB : Measurable[F.predictable] B) (w : ℝ) :
    MarkedPredictable F (jumpTest (relative A ξ γ X Y u v) B w) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hb : Measurable (fun z : (ℝ≥0 × Ω) × ℝ × ℝ => B z.1) := hB.comp measurable_fst
  have hr := (relative_pred ha hx hy).comp
    (measurable_fst.prodMk (measurable_snd.fst :
      Measurable (fun z : (ℝ≥0 × Ω) × ℝ × ℝ => z.2.1)))
  exact Measurable.ite ((measurableSet_lt (measurable_const (a := (0:ℝ))) hb).inter
    (measurableSet_lt (hb.add (measurable_const (a := w)))
      ((measurable_const (a := (1:ℝ))).add (hr.mul measurable_snd.snd)).log)) measurable_const measurable_const

theorem threshold_count [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (hu : RootBound a P A ξ γ u)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (hB : Measurable[F.predictable] B) (hw : 0 ≤ w) (T : ℝ≥0) :
    let R := relative A ξ γ X Y u v
    let Q := Bias.law P (ratio X Y d) T
    (∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (jumpTest R B w (ω,p)) ∂D.N ω ∂Q) ≤
      ENNReal.ofReal (exp (-(a.val-1)*w)) *
        ∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (jumpTest R B 0 (ω,p)) ∂D.N ω ∂Q := by
  intro R Q
  have hc (c : ℝ) := mass_compensator ha hA hξ hγ hx hy hu ho hd he T
    (jumpTest_pred ha hx hy hB c) (fun z => by unfold jumpTest exceed; split <;> simp)
  let f := fun c (z : Ω × Point) => ENNReal.ofReal
    (jumpFactor A ξ γ X Y u v z * jumpTest R B c z)
  have hm (c : ℝ) (ω : Ω) : Measurable (fun p => f c (ω,p)) :=
    ((jumpFactor_pred ha hx hy).measurable.mul
      (jumpTest_pred ha hx hy hB c).measurable).ennreal_ofReal.comp measurable_prodMk_left
  erw [hc w,hc 0,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  change (∫⁻ p in before T, f w (ω,p) ∂intensity a) ≤
    ENNReal.ofReal (exp (-(a.val-1)*w)) * ∫⁻ p in before T, f 0 (ω,p) ∂intensity a
  let : SigmaFinite timeMeasure := SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  rw [Control.before_intensity,lintegral_prod _ (hm w ω).aemeasurable,
    lintegral_prod _ (hm 0 ω).aemeasurable,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun s => ?_
  erw [lintegral_prod _ ((hm w ω).comp measurable_prodMk_left).aemeasurable,
    lintegral_prod _ ((hm 0 ω).comp measurable_prodMk_left).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun y => exceed_rate a (B (s,ω)) (r := R ω s y) hw (relative_nonneg ω s y)

end Unified.Local16
