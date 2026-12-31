import DotLocalizedEstimate

/-! The target tests use open balls and the original half-Laplacian heat kernel. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open Unified Unified.Local16 Unified.Local16.Strong SheTheorem
open G23.JointLaw (Regular WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord white_meas cell)
open Group17.StableArray
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
noncomputable section
namespace DotIntegrals.Localized
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

structure Query where
  v : ℝ≥0
  hv : 1 ≤ v
  hv' : v ≤ 2
  η : ℝ
  pos : 0 < η
  le : η ≤ 1

def ball (R : ℝ) := Metric.ball (0:ℝ) R
def annulus (R : ℝ) := ball R \ ball (R/4)

theorem ball_borel (R : ℝ) : MeasurableSet (ball R) := Metric.isOpen_ball.measurableSet

theorem annulus_borel (R : ℝ) : MeasurableSet (annulus R) :=
  (ball_borel R).diff (ball_borel _)

def Query.setTest (t : Query) (B : Set ℝ) (hb : MeasurableSet B) : Test where
  fn x := x.toMeasure.real B / t.η
  meas := by
    have m : Measurable (fun x : State => x.toMeasure) := measurable_subtypeVal
    exact ((Measure.measurable_coe hb).comp m).ennreal_toReal.div_const _
  nn x := div_nonneg measureReal_nonneg t.pos.le
  mono h := div_le_div_of_nonneg_right (real_le h B) t.pos.le

def Query.big (t : Query) (R : ℝ) := t.setTest (ball R) (ball_borel _)
def Query.small (t : Query) (R : ℝ) := t.big (R/4)
def Query.shell (t : Query) (R : ℝ) := t.setTest (annulus R) (annulus_borel _)
def Query.unit (t : Query) := t.setTest (Icc (-1:ℝ) 1) measurableSet_Icc

theorem Query.set_inc (t : Query) (B : Set ℝ) (hb : MeasurableSet B) (p : States) :
    inc (t.setTest B hb) p = amount B p / t.η := by
  simp only [inc,Query.setTest,amount,sub_div]

def avg (H : ℝ) (x : State) := ∫ y, heatKernel H y ∂x.toMeasure

theorem avg_int {H : ℝ} (h : 0 < H) (x : State) :
    Integrable (heatKernel H) x.toMeasure := by
  refine (integrable_const (heatKernel H 0)).mono'
    (continuous_heatKernel h).measurable.aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_of_nonneg (heatKernel_nonneg _ _)]
  exact heatKernel_le_at_zero h y

theorem avg_meas {H : ℝ} (h : 0 < H) : Measurable (avg H) := by
  have hm : Measurable (fun x : State => x.toMeasure) := measurable_subtypeVal
  have k := (continuous_heatKernel h).measurable
  convert ((Measure.measurable_lintegral k.ennreal_ofReal).comp hm).ennreal_toReal using 1
  funext ν
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (heatKernel_nonneg H))
    k.aestronglyMeasurable

def penalty (ε : ℝ≥0) : Test where
  fn x := (ε:ℝ)*avg 2 x
  meas := (avg_meas (by norm_num : (0:ℝ) < 2)).const_mul _
  nn x := mul_nonneg ε.2 (integral_nonneg (heatKernel_nonneg _))
  mono := by
    intro x y h
    exact mul_le_mul_of_nonneg_left
      (integral_mono_measure h (ae_of_all _ (heatKernel_nonneg _))
        (avg_int (by norm_num) y)) ε.2

def Query.full (t : Query) (R : ℝ) (ε : ℝ≥0) :=
  whole (t.small R) (t.shell R) (penalty ε)

theorem Query.full_eq (t : Query) {R : ℝ} (hr : 8 ≤ R) (ε : ℝ≥0) (x : State) :
    (t.full R ε).fn x = x.toMeasure.real (ball R) / t.η + (ε:ℝ) * avg 2 x := by
  have h : ball (R/4) ⊆ ball R := Metric.ball_subset_ball (by linarith)
  change x.toMeasure.real (ball (R/4)) / t.η +
    x.toMeasure.real (ball R \ ball (R/4)) / t.η + (ε:ℝ)*avg 2 x = _
  rw [← add_div,measureReal_add_sdiff (ball_borel _),union_eq_right.mpr h]

theorem Query.unit_le (t : Query) {R : ℝ} (hr : 8 ≤ R) (ε : ℝ≥0) (x : State) :
    t.unit.fn x ≤ (t.full R ε).fn x := by
  have sub : Icc (-1:ℝ) 1 ⊆ ball R := by
    intro y hy
    rw [ball,Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith [hy.1,hy.2]
  rw [t.full_eq hr]
  exact (div_le_div_of_nonneg_right (measureReal_mono sub) t.pos.le).trans
    (le_add_of_nonneg_right ((penalty ε).nn x))

def payoff (t : Query) (R : ℝ) (ε : ℝ≥0) (p : States) :=
  Real.exp (-(p.1.toMeasure.real (ball R) / t.η +
    (ε:ℝ) * ∫ y, heatKernel 2 y ∂p.1.toMeasure)) *
    (1 - Real.exp (-(amount (ball (R/4)) p / t.η)))

variable {E : Type} [MeasurableSpace E] {ρ : Measure E} [IsProbabilityMeasure ρ]
  {f : Reader E}

omit [IsProbabilityMeasure ρ] in
theorem Flow.physical_ball (h : Flow ρ f) (t : Query) {R : ℝ} (hr : 8 ≤ R) (ε : ℝ≥0)
    {p : States} (ord : Along p.1 p.2) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → States} (hm : Measurable X)
    (he : P.map X = ρ.map (states f p t.v)) :
    valAt ρ f t.v (payment (t.full R ε) (t.small R)) p = ∫ w, payoff t R ε (X w) ∂P := by
  rw [h.physical _ _ ord hm he]
  apply integral_congr_ae
  filter_upwards with w
  unfold Test.price Query.small Query.big
  rw [t.full_eq hr,t.set_inc]
  rfl

end DotIntegrals.Localized
end
