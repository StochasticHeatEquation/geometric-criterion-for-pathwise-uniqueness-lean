import Unified.DotTakeover.TerminalInterval.Volume
import Dot03Bridge.Group13Adapter
import Unified.Local16.StrongCoefficient

/-! The endpoint of the actual physical bridge suffices. In particular no
new density on the terminal time-slice is postulated. -/
noncomputable section
open MeasureTheory Set Filter SheTheorem
open Unified.Local16
open Unified.Local17.Physical (powerIndex)
open SHEClosed.Conditional (Scheme)
open Dot03Bridge (bridge finish dropEvent)
open scoped NNReal ENNReal
namespace Unified.TerminalInterval
universe v

def level (k : ℝ) (h : ℝ≥0) (y : ℝ) (μ : State) : ℝ :=
  (h:ℝ)^(-k) * HeatStart.evolve μ h y

def obs (k : ℝ) (h : ℝ≥0) (y : ℝ) (η : State) : ℝ :=
  (h:ℝ)^(-(k+1/2)) * η.toMeasure.real (Metric.ball y (Real.sqrt h))

def test (k : ℝ) (h : ℝ≥0) (y : ℝ) : ℝ → ℝ :=
  (Metric.ball y (Real.sqrt h)).indicator (fun _ => (h:ℝ)^(-(k+1/2)))

theorem obs_integral (k : ℝ) (h : ℝ≥0) (y : ℝ) (η : State) :
    obs k h y η = ∫ x, test k h y x ∂η.toMeasure := by
  unfold obs test
  rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_comm]

theorem test_div (k : ℝ) (h : ℝ≥0) (y x : ℝ) :
    test k h y x =
      (Metric.ball y (Real.sqrt h)).indicator (fun _ => (1:ℝ)) x / (h:ℝ)^(k+1/2) := by
  unfold test
  rw [Real.rpow_neg h.coe_nonneg]
  by_cases he : x ∈ Metric.ball y (Real.sqrt h)
  · simp only [indicator_of_mem he, one_div]
  rw [indicator_of_notMem he, indicator_of_notMem he, zero_div]

theorem obs_meas (k : ℝ) (h : ℝ≥0) (y : ℝ) : Measurable (obs k h y) := by
  have m : Measurable (fun η : State => η.toMeasure) := measurable_subtypeVal
  have mb : MeasurableSet (Metric.ball y (Real.sqrt h)) := measurableSet_ball
  exact measurable_const.mul ((Measure.measurable_coe mb).comp m).ennreal_toReal

theorem level_nonneg (k : ℝ) (h : ℝ≥0) (y : ℝ) (μ : State) : 0 ≤ level k h y μ :=
  mul_nonneg (Real.rpow_nonneg h.coe_nonneg _) (HeatStart.nonneg _ _ _)

theorem level_meas (k : ℝ) {h : ℝ≥0} (hh : 0 < h) (y : ℝ) :
    Measurable (level k h y) := by
  have mf : Measurable (fun x => heatKernel h (y-x)) :=
    (continuous_heatKernel (NNReal.coe_pos.mpr hh)).measurable.comp
      (measurable_const.sub measurable_id)
  have m : Measurable (fun μ : State => μ.toMeasure) := measurable_subtypeVal
  have he : Measurable (fun μ : State => HeatStart.evolve μ h y) := by
    convert ((Measure.measurable_lintegral mf.ennreal_ofReal).comp m).ennreal_toReal using 1
    funext μ
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => heatKernel_nonneg _ _)
      mf.aestronglyMeasurable
  exact measurable_const.mul he

def c₀ := gain / 4
theorem c₀_pos : 0 < c₀ := div_pos gain_pos (by norm_num)

private theorem threshold {h : ℝ≥0} (hh : 0 < h) (k : ℝ) (μ : State) (y : ℝ) :
    (h:ℝ)^(-(k+1/2)) *
      (gain * HeatStart.evolve μ h y / 2 * (Real.sqrt h / 2)) = c₀ * level k h y μ := by
  have hp := NNReal.coe_pos.mpr hh
  have H : (h:ℝ)^(-(k+1/2)) * Real.sqrt h = (h:ℝ)^(-k) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp, show -(k+1/2)+(1/2:ℝ) = -k by ring]
  unfold c₀ level
  rw [← H]
  ring

private theorem endpoint {Ω : Type v} [MeasurableSpace Ω] (X : Paths.Process Ω) {h : ℝ≥0} (hh : 0 < h)
    (x t : ℝ) : {w | finish X hh w x < t} ⊆ dropEvent X hh x t := by
  intro w hw
  let A := fun s : Icc (0:ℝ≥0) h => bridge X hh x s.val w
  have hb : BddBelow (range A) := ⟨0,by
    rintro _ ⟨s,rfl⟩
    exact Dot03Bridge.bridge_nonneg _ _ _ _ _⟩
  change iInf A ≤ t
  refine (ciInf_le hb ⟨h,bot_le,le_rfl⟩).trans ?_
  change bridge X hh x h w ≤ t
  rw [bridge, ite_eq_right (lt_irrefl _)]
  exact le_of_lt hw

private theorem change_rate {h : ℝ≥0} (hh : 0 < h) {c γ : ℝ}
    (hc : 0 < c) (hg : γ < 1) (k : ℝ) (μ : State) {x y : ℝ}
    (hx : gain * HeatStart.evolve μ h y ≤ HeatStart.evolve μ h x) :
    Real.exp (-c * (HeatStart.evolve μ h x / (h:ℝ)^k)^(1-γ)) ≤
      Real.exp (-(c * gain^(1-γ)) * (level k h y μ)^(1-γ)) := by
  have p : 0 < (h:ℝ)^k := Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hh) _
  have H : gain * level k h y μ ≤ HeatStart.evolve μ h x / (h:ℝ)^k := by
    unfold level
    rw [Real.rpow_neg h.coe_nonneg, mul_comm ((h:ℝ)^k)⁻¹,
      ← mul_assoc, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hx p.le
  have hq := Real.rpow_le_rpow (mul_nonneg gain_pos.le (level_nonneg _ _ _ _))
    H (sub_nonneg.mpr hg.le)
  rw [Real.mul_rpow gain_pos.le (level_nonneg _ _ _ _)] at hq
  apply Real.exp_le_exp.mpr
  rw [neg_mul c, neg_mul, mul_assoc c]
  exact neg_le_neg (mul_le_mul_of_nonneg_left hq hc.le)

def Ordinary (α γ c C : ℝ) : Prop :=
  ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : State}
    {d : ClockRoot.Driver P F α} {b : Scheme α},
    SchemePath d b γ μ X u → ∀ (h : ℝ≥0), 0 < h → ∀ y : ℝ,
      P.real {w | obs (powerIndex α γ) h y (X h w) < c₀ * level (powerIndex α γ) h y μ} ≤
        C * Real.exp (-c * (level (powerIndex α γ) h y μ)^(1-γ))

set_option maxHeartbeats 1000000 in
theorem ordinary_of_bridge {α γ : ℝ} (hg : γ < 1)
    (H : Dot03Bridge.AllBridges.{v} α γ (1/2)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ Ordinary.{v} α γ c C := by
  obtain ⟨c,C,hc,hC,desk⟩ := H
  let k := powerIndex α γ
  let c' := c * gain^(1-γ)
  have pc : 0 < c' := mul_pos hc (Real.rpow_pos_of_pos gain_pos _)
  refine ⟨c', 2*C, pc, by positivity, ?_⟩
  intro Ω m P hP F hF hR X u μ d b path h hh y
  have hp := NNReal.coe_pos.mpr hh
  obtain ⟨_,_,_,mf,density,tail⟩ :=
    desk (d:=d) (b:=b) (u:=u) (μ:=μ) path h hh
  have mx : Measurable (X h) := by
    cases d with
    | white W =>
      change SHEClosed.Actual.Tight.Series.WhitePath W b γ μ X u at path
      exact (path.data.adapted h).mono (F.le h) le_rfl
    | marked D =>
      change SHEClosed.Actual.Tight.Series.MarkedPath D b γ μ X u at path
      exact (path.data.adapted h).mono (F.le h) le_rfl
  have mf' : Measurable (Function.uncurry (finish X hh)) :=
    mf.mono (MeasurableSpace.prod_mono (F.le h) le_rfl) le_rfl
  obtain ⟨I,mI,sub,fin,len,near⟩ := half_interval μ hp y
  let t := gain * HeatStart.evolve μ h y / 2
  have pt : 0 ≤ t := div_nonneg (mul_nonneg gain_pos.le (HeatStart.nonneg _ _ _)) (by norm_num)
  let D := C * Real.exp (-c' * (level k h y μ)^(1-γ))
  have low : ∀ x ∈ I, P.real {w | finish X hh w x < t} ≤ D := by
    intro x hx
    have l : t ≤ 1/2 * HeatStart.evolve μ h x := by
      unfold t
      linarith [near x hx]
    have sub' : {w | finish X hh w x < t} ⊆
        dropEvent X hh x (1/2 * HeatStart.evolve μ h x) :=
      fun w hw => endpoint X hh x _ (show finish X hh w x < _ from lt_of_lt_of_le hw l)
    exact (measureReal_mono sub').trans (((tail x).2.2).trans
      (mul_le_mul_of_nonneg_left (change_rate hh hc hg k μ (near x hx)) hC.le))
  rw [mul_assoc]
  refine interval_cost (P:=P) (Y:=X h) (B:=Metric.ball y (Real.sqrt h))
    mf' density mI sub fin (by rw [len]; exact Real.sqrt_pos.mpr hp) pt low
    (measurableSet_lt ((obs_meas k h y).comp mx) measurable_const) ?_
  intro w hw
  rw [len]
  change obs k h y (X h w) < c₀ * level k h y μ at hw
  rw [← threshold hh k μ y] at hw
  exact lt_of_mul_lt_mul_left hw (Real.rpow_nonneg h.coe_nonneg _)

theorem ordinary_terminal_interval_mass {α γ : ℝ} (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1/α ≤ γ) (hg' : γ < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ Ordinary.{v} α γ c C :=
  ordinary_of_bridge hg' (Dot03Bridge.bridge_descent_original.{v} ha ha' hg hg'
    (by norm_num [Set.mem_Ioo]))

theorem ordinary_literal {α γ : ℝ} (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1/α ≤ γ) (hg' : γ < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ 0 < c₀ ∧
    ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
      {Y : Paths.Process Ω} {u : Paths.Field Ω} {σ : State}
      {d : ClockRoot.Driver P F α} {b : Strong.Fixed α},
      SchemePath d b.scheme γ σ Y u → ∀ h : ℝ≥0, 0 < h → ∀ y : ℝ,
        let k := powerIndex α γ
        let U := (h:ℝ)^(-k) * HeatStart.evolve σ h y
        P.real {w | (∫ x, test k h y x ∂(Y h w).toMeasure) < c₀ * U} ≤
          C * Real.exp (-c * U^(1-γ)) := by
  obtain ⟨c,C,hc,hC,h⟩ := ordinary_terminal_interval_mass.{v} ha ha' hg hg'
  refine ⟨c,C,hc,hC,c₀_pos,?_⟩
  intro Ω m P hP F hF hR Y u σ d b hy t ht y k U
  simp_rw [← obs_integral]
  exact h (d:=d) (b:=b.scheme) hy t ht y

end Unified.TerminalInterval
