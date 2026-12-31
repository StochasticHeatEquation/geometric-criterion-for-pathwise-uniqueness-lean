import Unified.Laplace30.VisitNoise
import Unified.Laplace30.VisitSignal

/-! Uniform decay for the unit indicator at large starts, with no
bridge descent or coarse-test input. The estimate is polynomial.
Only the qualitative decay is needed for the first visit. -/
open MeasureTheory ProbabilityTheory Set Filter Real SheTheorem
open Unified.Local16 Unified.Local16.RootAux
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.Coarse.FirstVisit

universe u
set_option maxHeartbeats 400000
variable {α γ : ℝ} {K : Terminal} {r : Regularization α}

theorem scaled_mass {π₀ : State} (hp : IsProbabilityMeasure π₀.toMeasure)
    {A : ℝ} (_ha : 0 ≤ A) :
    (A.toNNReal • π₀ : State).toMeasure univ = ENNReal.ofReal A := by
  rw [FiniteMeasure.toMeasure_smul,smul_apply,measure_univ,ENNReal.smul_def,smul_eq_mul,mul_one]
  rfl

theorem terminal_error (ok : Admissible α γ) (hs : SchemeTerminal.{u} r γ 1 K)
    {f : ℝ →ᵇ ℝ} (hf : Gaussian.IsTest f) (t : Test f 1)
    {π₀ : State} (hp : IsProbabilityMeasure π₀.toMeasure)
    {A : ℝ} (hA : 1 ≤ A) :
    let μ := A.toNNReal • π₀
    (∫ η, |obs f η - Gaussian.pair μ (Mild.heat f 1)| ∂K μ) ≤
      (errorCost α γ f).toReal * A ^ γ := by
  let μ := A.toNNReal • π₀
  let M := Gaussian.pair μ (Mild.heat f 1)
  have ha := zero_le_one.trans hA
  have hmass : μ.toMeasure univ = ENNReal.ofReal A := scaled_mass hp ha
  have h₁ : 1 ≤ μ.toMeasure univ := by
    rw [hmass, ←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hA
  obtain ⟨Ω,m,P,ip,F,iF,jF,D,X,a,q,eq⟩ := hs μ
  let _ := m
  let _ := ip
  let _ := iF
  let _ := jF
  have mx := ((scheme_data q).adapted 1).mono (F.le 1) le_rfl
  have me : Measurable (fun η => |obs f η - M|) :=
    continuous_abs.measurable.comp (t.obs_meas.sub (measurable_const (a:=M)))
  have b := fluctuation ok q h₁ hf
  rw [hmass] at b
  have fin := ENNReal.mul_ne_top (errorCost_fin ok f)
    (ENNReal.rpow_ne_top_of_nonneg ok.pos.le (ENNReal.ofReal_ne_top (r:=A)))
  have hb := ENNReal.toReal_mono fin b
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal ha] at hb
  change (∫ η, |obs f η - M| ∂K μ) ≤ _
  rw [eq, integral_map mx.aemeasurable me.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => abs_nonneg _))
      (me.comp mx).aestronglyMeasurable]
  exact hb

theorem scalar_price {x y m : ℝ} (hx : 0 ≤ x) (hy : y ≤ m) :
    y * exp (-x) ≤ 1 + |x-m| := by
  have hy' : y ≤ exp x + |x-m| := by linarith [add_one_le_exp x,neg_le_abs (x-m)]
  calc
    _ ≤ (exp x + |x-m|) * exp (-x) := mul_le_mul_of_nonneg_right hy' (exp_pos _).le
    _ ≤ _ := by
      rw [add_mul,← exp_add,add_neg_cancel,exp_zero]
      exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _)
        (exp_le_one_iff.mpr (neg_nonpos.mpr hx)))

theorem polynomial_price (ok : Admissible α γ) (hs : SchemeTerminal.{u} r γ 1 K)
    {f : ℝ →ᵇ ℝ} (hf : Gaussian.IsTest f) (t : Test f 1)
    (sub : ∀ x, f x ≤ windowOne x)
    {π₀ : State} (hp : IsProbabilityMeasure π₀.toMeasure)
    (hi : Integrable (fun y : ℝ => y^2) π₀.toMeasure)
    (hm : (∫ y, y^2 ∂π₀.toMeasure) ≤ 1) {A : ℝ} (hA : 1 ≤ A) :
    (base 1 / 2 * ∫ x, f x) * A * value K f (A.toNNReal • π₀) ≤
      1 + (errorCost α γ f).toReal * A ^ γ := by
  let μ := A.toNNReal • π₀
  let M := Gaussian.pair μ (Mild.heat f 1)
  let a := (base 1 / 2 * ∫ x, f x) * A
  have hM : a ≤ M := signal hf t sub hp hi hm hA
  have ip := hs.prob μ
  have iy : Integrable (fun η => |obs f η - M|) (K μ) :=
    (((hs.mean zero_lt_one μ _ _ t).1).sub (integrable_const M)).abs
  have h : (∫ η, a * payoff f η ∂K μ) ≤ ∫ η, 1 + |obs f η - M| ∂K μ :=
    integral_mono ((t.payoff_int _).const_mul _) ((integrable_const _).add iy)
      (fun η => scalar_price (t.obs_nn η) hM)
  rw [integral_const_mul,integral_add (integrable_const _) iy,integral_const,
    probReal_univ,one_smul] at h
  exact h.trans (add_le_add le_rfl (terminal_error ok hs hf t hp hA))

theorem large_start (ok : Admissible α γ) {L : ℝ} (hL : 0 < L) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ r : Regularization α, ∀ K : Terminal, SchemeTerminal.{u} r γ 1 K →
      ∀ π₀ : State, IsProbabilityMeasure π₀.toMeasure →
      Integrable (fun y : ℝ => y^2) π₀.toMeasure → (∫ y, y^2 ∂π₀.toMeasure) ≤ 1 →
      value K windowOne (A.toNNReal • π₀) ≤ L / 2 := by
  obtain ⟨f,hf,t,sub,hpos⟩ := inner_test
  let a := base 1 / 2 * ∫ x, f x
  let C := (errorCost α γ f).toReal
  have ha : 0 < a := mul_pos (half_pos (base_pos 1)) hpos
  have he : 0 < a * (L / 2) := mul_pos ha (half_pos hL)
  obtain ⟨A,hA,hpow⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_atTop (sub_pos.mpr ok.sub)).eventually
      (eventually_ge_atTop ((1+C)/(a*(L/2)))))).exists
  have hAp := zero_lt_one.trans_le hA
  have bk : 1 + C*A^γ ≤ a*A*(L/2) := by
    have h₁ : 1 ≤ A ^ γ := Real.one_le_rpow hA ok.pos.le
    have h₂ := (div_le_iff₀ he).mp hpow
    calc
      _ ≤ (1+C)*A^γ := by rw [add_mul,one_mul]; exact add_le_add h₁ le_rfl
      _ ≤ (A^(1-γ) * (a*(L/2))) * A^γ := mul_le_mul_of_nonneg_right h₂
        (Real.rpow_nonneg hAp.le _)
      _ = _ := by
        rw [mul_right_comm,← Real.rpow_add hAp, sub_add_cancel,Real.rpow_one]
        ring
  refine ⟨A,hA,?_⟩
  intro r K hs π₀ hp hi hm
  let μ := A.toNNReal • π₀
  have up : value K f μ ≤ L / 2 := by
    apply le_of_mul_le_mul_left _ (mul_pos ha hAp)
    exact (polynomial_price ok hs hf t sub hp hi hm hA).trans bk
  have ip := hs.prob μ
  refine le_trans ?_ up
  refine integral_mono (test_one.payoff_int (K μ)) (t.payoff_int _) ?_
  intro η
  exact exp_le_exp.mpr (neg_le_neg (integral_mono (t.int η) (test_one.int η) sub))

end Unified.Laplace30.Coarse.FirstVisit
