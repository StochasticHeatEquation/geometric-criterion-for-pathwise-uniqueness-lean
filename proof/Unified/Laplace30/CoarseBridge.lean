import Unified.Laplace30.SchemeShort
import Unified.Laplace30.CoarseUniform

/-! Bridge descent at beta=1/2 implies the coarse upper estimate for
all eta>0. The increment step only needs eta<=length and a lower
bound for the single radius-three ball. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Coarse

universe u
local instance : BorelSpace State := Theory15.stateBorel

def windowTest (J : Set ℝ) (η : ℝ) := J.indicator (fun _ => 1/η)

theorem window_test {J : Set ℝ} (mj : MeasurableSet J) {η : ℝ} (he : 0 < η) :
    Test (windowTest J η) (1/η) := by
  refine ⟨measurable_const.indicator mj,indicator_nonneg (fun _ _ => by positivity),?_⟩
  intro x
  unfold windowTest
  by_cases hx : x ∈ J
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    positivity

theorem window_obs {J : Set ℝ} (mj : MeasurableSet J) (η : ℝ) (μ : State) :
    obs (windowTest J η) μ = μ.toMeasure.real J / η := by
  rw [obs,windowTest,integral_indicator mj,setIntegral_const,smul_eq_mul,mul_one_div]

variable {α γ B c C : ℝ} {r : Regularization α} {T : ℝ≥0} {P : Terminal}

def BridgeHalf (r : Regularization α) (γ : ℝ) (T : ℝ≥0) (c C : ℝ) : Prop :=
  ∀ (Ω : Type u) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (F : Filtration ℝ≥0 m) [F.IsComplete Q] [F.IsRightContinuous]
    (D : ClockRoot.Driver Q F α) (μ : State) (X : Paths.Process Ω) (a : Paths.Field Ω),
    SchemePath D r.scheme γ μ X a →
    ∃ g : Ω → ℝ → ℝ, Measurable (Function.uncurry g) ∧
      (∀ᵐ ω ∂Q, Integrable (g ω) ∧ (∀ᵐ x, 0 ≤ g ω x) ∧
        ∀ J, MeasurableSet J → (X T ω).toMeasure.real J = ∫ x in J, g ω x) ∧
      ∀ᵐ x, Q.real {ω | g ω x < HeatStart.evolve μ T x / 2} ≤
        C * exp (-(c * (HeatStart.evolve μ T x / (T:ℝ)^(powerIndex α γ))^(1-γ)))

def coarseRate (B c k γ : ℝ) :=
  min (c * (base B / 2 / (2:ℝ)^k)^(1-γ)) (base B / 8)

theorem coarseRate_pos (B : ℝ) (hc : 0 < c) (k γ : ℝ) : 0 < coarseRate B c k γ := by
  have := base_pos B
  unfold coarseRate
  positivity

theorem scaled_heat {A v x : ℝ} (hB : 0 ≤ B) (hv : 1 ≤ v) (hv' : v ≤ 2)
    (hx : |x| ≤ 2) (π₀ : State) (hp : IsProbabilityMeasure π₀.toMeasure)
    (hi : Integrable (fun y : ℝ => y^2) π₀.toMeasure)
    (hm : (∫ y, y^2 ∂π₀.toMeasure) ≤ B) (hA : 0 ≤ A) :
    A * (base B / 2) ≤ HeatStart.evolve (A.toNNReal • π₀) v x := by
  unfold HeatStart.evolve
  rw [FiniteMeasure.toMeasure_smul,integral_smul_nnreal_measure,NNReal.smul_def,Real.coe_toNNReal _ hA,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (uniform_heat hB hv hv' hx π₀ hp hi hm) hA

theorem value_mono_window (ip : ∀ μ, IsProbabilityMeasure (P μ))
    {J : Set ℝ} (mj : MeasurableSet J) (hj : J ⊆ Icc (-2:ℝ) 2)
    {η : ℝ} (he : 0 < η) (μ : State) :
    value P (windowTest (Metric.ball 0 3) η) μ ≤ value P (windowTest J η) μ := by
  letI := ip μ
  have t₁ := window_test (J := Metric.ball 0 3) measurableSet_ball he
  have t₂ := window_test mj he
  apply integral_mono (t₁.payoff_int _) (t₂.payoff_int _)
  intro ν
  apply exp_le_exp.mpr
  apply neg_le_neg
  rw [window_obs mj,window_obs measurableSet_ball]
  apply div_le_div_of_nonneg_right _ he.le
  refine measureReal_mono ?_
  intro x hx
  rw [Metric.mem_ball,Real.dist_eq,sub_zero]
  exact lt_of_le_of_lt (abs_le.mpr (hj hx)) (by norm_num)

theorem actual_coarse_upper (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hB : 0 ≤ B) (hc : 0 < c) (hC : 0 < C)
    (hv : 1 ≤ (T:ℝ)) (hv' : (T:ℝ) ≤ 2) (hs : SchemeTerminal.{u} r γ T P)
    (hb : BridgeHalf.{u} r γ T c C)
    (π₀ : State) (hp : IsProbabilityMeasure π₀.toMeasure)
    (hi : Integrable (fun y : ℝ => y^2) π₀.toMeasure)
    (hm : (∫ y, y^2 ∂π₀.toMeasure) ≤ B)
    {J : Set ℝ} (mj : MeasurableSet J) (hj : J ⊆ Icc (-2:ℝ) 2) (hj' : 0 < volume.real J)
    {η A : ℝ} (he : 0 < η) (hA : 1 ≤ A) :
    let d := coarseRate B c (powerIndex α γ) γ
    value P (windowTest J η) (A.toNNReal • π₀) ≤
      2*C * exp (-(d*A^(1-γ))) + exp (-(d*A*volume.real J/η)) := by
  let k := powerIndex α γ
  let d := coarseRate B c k γ
  have ht : 0 < (T:ℝ) := zero_lt_one.trans_le hv
  have hα := zero_lt_one.trans ha.1
  have hk : 0 ≤ k := div_nonneg (by linarith [ha.2]) (by nlinarith [hg.2])
  have hγ := sub_pos.mpr hg.2
  have hpA := zero_lt_one.trans_le hA
  have hx := base_pos B
  let M := A * (base B / 4)
  have hM : 0 < M := by unfold M; positivity
  let μ := A.toNNReal • π₀
  obtain ⟨Ω,m,Q,ip,F,iF,jF,D,X,a,sol,eq⟩ := hs μ
  letI := m
  letI := ip
  letI := iF
  letI := jF
  obtain ⟨g,mg,hd,htail⟩ := hb Ω Q F D μ X a sol
  have bad : ∀ᵐ x ∂volume.restrict J, Q.real {ω | g ω x < M} ≤
      C * exp (-(d*A^(1-γ))) := by
    filter_upwards [ae_restrict_of_ae htail,ae_restrict_mem mj] with x tx hJ
    have heat : A * (base B/2) ≤ HeatStart.evolve μ T x :=
      scaled_heat hB hv hv' (abs_le.mpr (hj hJ)) π₀ hp hi hm hpA.le
    have sub : {ω | g ω x < M} ⊆ {ω | g ω x < HeatStart.evolve μ T x / 2} := by
      intro ω hω
      change g ω x < M at hω
      change g ω x < HeatStart.evolve μ T x / 2
      exact lt_of_lt_of_le hω (by unfold M; linarith)
    have lower : A * (base B/2 / (2:ℝ)^k) ≤ HeatStart.evolve μ T x / (T:ℝ)^k := by
      rw [← mul_div_assoc]
      exact div_le_div₀ (le_trans (by positivity) heat) heat (by positivity)
        (Real.rpow_le_rpow ht.le hv' hk)
    refine (measureReal_mono (μ := Q) sub).trans (tx.trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg ?_)) hC.le))
    refine (mul_le_mul_of_nonneg_right (min_le_left _ (base B/8)) (by positivity)).trans ?_
    have hh := Real.rpow_le_rpow (by positivity) lower hγ.le
    rw [Real.mul_rpow hpA.le (by positivity)] at hh
    rw [mul_right_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left hh hc.le
  have hf := window_test mj he
  have mx := ((scheme_data sol).adapted T).mono (F.le T) le_rfl
  have hfin : volume J ≠ ∞ := (lt_of_le_of_lt (measure_mono hj) measure_Icc_lt_top).ne
  have hz : Measurable (fun ω => obs (windowTest J η) (X T ω)) := hf.obs_meas.comp mx
  have e : ∀ᵐ ω ∂Q, obs (windowTest J η) (X T ω) = (∫ x in J, g ω x) / η := by
    filter_upwards [hd] with ω hw
    rw [window_obs mj,hw.2.2 J mj]
  have hupper := interval_average_upper mj hfin hj' mg
    (hd.mono fun _ h => ae_restrict_of_ae h.2.1)
    (hd.mono fun _ h => h.1.integrableOn) hM he bad hz e
  change value P (windowTest J η) μ ≤ _
  rw [value,eq,integral_map mx.aemeasurable (show Measurable (payoff (windowTest J η)) from hf.obs_meas.neg.exp).aestronglyMeasurable]
  refine hupper.trans (add_le_add (by rw [mul_assoc]) (exp_le_exp.mpr (neg_le_neg ?_)))
  have hd' : d ≤ base B / 8 := min_le_right ..
  calc
    d*A*volume.real J/η ≤ (base B/8)*A*volume.real J/η :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hd' hpA.le) hj'.le) he.le
    _ = M*volume.real J/(2*η) := by unfold M; ring

theorem actual_coarse_increment {L : ℝ}
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hB : 0 ≤ B) (hc : 0 < c) (hC : 0 < C) (hL : 0 < L)
    (mesh : Passage22.{u} ha hg) :
    ∃ b : ℝ, 0 < b ∧ ∀ (r : Regularization α) (T : ℝ≥0), 1 ≤ (T:ℝ) → (T:ℝ) ≤ 2 →
      ∀ P : Terminal, SchemeTerminal.{u} r γ T P → BridgeHalf.{u} r γ T c C →
      ∀ (μ π₀ : State), IsProbabilityMeasure π₀.toMeasure →
      Integrable (fun y : ℝ => y^2) π₀.toMeasure → (∫ y, y^2 ∂π₀.toMeasure) ≤ B →
      ∀ J : Set ℝ, MeasurableSet J → J ⊆ Icc (-2:ℝ) 2 →
      ∀ η z : ℝ, 0 < η → η ≤ volume.real J → z ∈ Icc (0:ℝ) 1 →
      L ≤ value P (windowTest (Metric.ball 0 3) η) μ →
      b*z ≤ delta P (windowTest J η) μ (z.toNNReal • π₀) := by
  obtain ⟨b,hb,H⟩ := difference_from_two_sides (C := 2*C) hg.2 hL
    (coarseRate_pos B hc (powerIndex α γ) γ)
  refine ⟨b,hb,?_⟩
  intro r T hv hv' P hs hbridge μ π₀ hp hi hm J mj hj η z he he' hz hl
  have ht : 0 < T := NNReal.coe_pos.mp (zero_lt_one.trans_le hv)
  obtain ⟨R,hw,hcut⟩ := mesh T ht r P hs
  obtain ⟨hconv,_,hdec⟩ :=
    Mesh.actual_order ht hs.prob (hs.mean ht) hw hcut (window_test mj he)
  exact H _ hconv hdec μ π₀ (volume.real J) η z he he' hz
    (hl.trans (value_mono_window hs.prob mj hj he μ))
    (fun A hA => actual_coarse_upper ha hg hB hc hC hv hv' hs hbridge π₀ hp hi hm mj hj
      (he.trans_le he') he hA)

end Unified.Laplace30.Coarse
