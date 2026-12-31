import Unified.DotTakeover.TerminalInterval.Ordinary
import Unified.Local18.Descent

/-! Deterministic-start Laplace estimate. The envelope follows the
L30 Biased.lean calculation, now applied directly on a physical path. -/
noncomputable section
open MeasureTheory Set Filter
open Unified.Local16
open Unified.Local17.Physical (powerIndex)
open SHEClosed.Conditional (Scheme)
open scoped NNReal ENNReal
namespace Unified.TerminalInterval
universe v

def pay (k : ℝ) (h : ℝ≥0) (y : ℝ) (η : State) := Real.exp (-(obs k h y η))

theorem pay_meas (k : ℝ) (h : ℝ≥0) (y : ℝ) : Measurable (pay k h y) :=
  (obs_meas k h y).neg.exp

theorem pay_le (k : ℝ) (h : ℝ≥0) (y : ℝ) (η : State) : pay k h y η ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (Real.rpow_nonneg h.coe_nonneg _) measureReal_nonneg))

theorem pay_norm (k : ℝ) (h : ℝ≥0) (y : ℝ) (η : State) : ‖pay k h y η‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (show 0 ≤ pay k h y η from (Real.exp_pos _).le)]
  exact pay_le _ _ _ _

theorem pay_down (k : ℝ) (h : ℝ≥0) (y : ℝ) (μ ν : State)
    (ho : ν.toMeasure ≤ μ.toMeasure) : pay k h y μ ≤ pay k h y ν := by
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) (ho _))
    (Real.rpow_nonneg h.coe_nonneg _)

def bound (C p k : ℝ) (h : ℝ≥0) (y : ℝ) (η : State) : ℝ :=
  C * (1+level k h y η)^(-p)

theorem bound_meas (C p k : ℝ) {h : ℝ≥0} (hh : 0 < h) (y : ℝ) :
    Measurable (bound C p k h y) := by
  have hu : Measurable (fun η : State => (1:ℝ) + level k h y η) :=
    measurable_const.add (level_meas k hh y)
  exact (show Measurable (fun _ : State => C) from measurable_const).mul (hu.pow_const (-p))

theorem bound_norm {C p : ℝ} (hC : 0 < C) (hp : 0 < p) (k : ℝ) (h : ℝ≥0)
    (y : ℝ) (η : State) : ‖bound C p k h y η‖ ≤ C := by
  have hn := level_nonneg k h y η
  unfold bound
  rw [Real.norm_of_nonneg (by positivity)]
  apply mul_le_of_le_one_right hC.le
  rw [Real.rpow_neg (by positivity)]
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) hp.le)

theorem envelope {b q p : ℝ} (hb : 0 < b) (hq : 0 < q) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 ≤ u →
      Real.exp (-b * u^q) ≤ C * (1+u)^(-p) := by
  obtain ⟨M,hM⟩ := Local18.exp_power_cut hb hq p
  let R := max 1 M
  have hR : 1 ≤ R := le_max_left ..
  have hR' : 0 < R := by linarith
  refine ⟨max ((1+R)^p) ((2:ℝ)^p),by positivity,?_⟩
  intro u hu
  rw [Real.rpow_neg (by positivity : 0 ≤ 1+u),← div_eq_mul_inv,
    le_div_iff₀ (by positivity : 0 < (1+u)^p)]
  rcases le_total u R with hs | hs
  · have hx := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (Real.rpow_nonneg hu q))
    exact (mul_le_of_le_one_left (by positivity) hx).trans
      ((Real.rpow_le_rpow (by positivity : 0 ≤ 1+u) (by linarith : 1+u ≤ 1+R) hp.le).trans
        (le_max_left ..))
  · have hm := hM u ((le_max_right _ _).trans hs) (hR'.trans_le hs)
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity : 0 ≤ 1+u)
      (by linarith : 1+u ≤ 2*u) hp.le) (Real.exp_pos _).le).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hu]
    calc
      _ = (2:ℝ)^p * (u^p * Real.exp (-b * u^q)) := by ring
      _ ≤ _ := (mul_le_of_le_one_right (by positivity) hm).trans (le_max_right ..)

theorem split_pay {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → State} (mY : Measurable Y)
    (k : ℝ) (h : ℝ≥0) (y t : ℝ) :
    (∫ w, pay k h y (Y w) ∂P) ≤ P.real {w | obs k h y (Y w) < t} + Real.exp (-t) := by
  let E := {w | obs k h y (Y w) < t}
  have mE : MeasurableSet E := measurableSet_lt ((obs_meas k h y).comp mY) measurable_const
  have ip : Integrable (fun w => pay k h y (Y w)) P :=
    .of_bound ((pay_meas k h y).comp mY).aestronglyMeasurable 1
      (ae_of_all _ fun w => pay_norm k h y (Y w))
  have hi := (integrable_const (μ:=P) (1:ℝ)).indicator mE
  have hj := integrable_const (μ:=P) (Real.exp (-t))
  refine (integral_mono ip (hi.add hj) ?_).trans_eq ?_
  · intro w
    by_cases hw : w ∈ E
    · simp only [Pi.add_apply,indicator_of_mem hw]
      exact (pay_le _ _ _ _).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · simp only [Pi.add_apply,indicator_of_notMem hw,zero_add]
      exact Real.exp_le_exp.mpr (neg_le_neg (le_of_not_gt hw))
  simp only [Pi.add_apply]
  rw [integral_add hi hj,integral_indicator mE,setIntegral_const,smul_eq_mul,mul_one]
  simp [E]

def Laplace (α γ p C : ℝ) : Prop :=
  ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : State}
    {d : ClockRoot.Driver P F α} {b : Scheme α},
    SchemePath d b γ μ X u → ∀ (h : ℝ≥0), 0 < h → ∀ y : ℝ,
      (∫ w, pay (powerIndex α γ) h y (X h w) ∂P) ≤ bound C p (powerIndex α γ) h y μ

theorem weak_data {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : State}
    {d : ClockRoot.Driver P F α} {b : Scheme α}
    (path : SchemePath d b γ μ X u) : Paths.WeakData P F α μ X u := by
  cases d with
  | white W =>
    change SHEClosed.Actual.Tight.Series.WhitePath W b γ μ X u at path
    exact path.data
  | marked D =>
    change SHEClosed.Actual.Tight.Series.MarkedPath D b γ μ X u at path
    exact path.data

theorem ordinary_laplace {α γ p : ℝ} (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1/α ≤ γ) (hg' : γ < 1) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ Laplace.{v} α γ p C := by
  obtain ⟨c,C,hc,hC,H⟩ := ordinary_terminal_interval_mass.{v} ha ha' hg hg'
  obtain ⟨B,hB,b⟩ := envelope hc (sub_pos.mpr hg') hp
  obtain ⟨A,hA,a⟩ := envelope c₀_pos (by norm_num : (0:ℝ) < 1) hp
  refine ⟨C*B+A,by positivity,?_⟩
  intro Ω m P hP F hF hR X u μ d z path h hh y
  let k := powerIndex α γ
  have hv := H (d:=d) (b:=z) (u:=u) (μ:=μ) path h hh y
  have hx := ((weak_data (d:=d) (b:=z) (u:=u) (μ:=μ) path).adapted h).mono
    (F.le h) le_rfl
  have hu := level_nonneg k h y μ
  have hn := a _ hu
  rw [Real.rpow_one,neg_mul] at hn
  refine (split_pay (P:=P) hx k h y (c₀ * level k h y μ)).trans ?_
  unfold bound
  rw [add_mul,mul_assoc C]
  exact add_le_add (hv.trans (mul_le_mul_of_nonneg_left (b _ hu) hC.le)) hn

end Unified.TerminalInterval
