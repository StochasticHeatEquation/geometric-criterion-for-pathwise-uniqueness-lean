import Unified.Laplace30.Terminal
import Unified.Local18.Descent
import Unified.Local18.TailGrid
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! The ordinary small-interval estimate, the deterministic ordered-pair
correlation and restart enter separately. No division by the random mass
difference occurs, including on its zero set. -/

open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30

def intervalTest (y h k : ℝ) : ℝ → ℝ :=
  (Metric.ball y (Real.sqrt h)).indicator (fun _ => h ^ (-(k+1/2)))

def heatLevel (y h k : ℝ) (μ : State) :=
  h^(-k) * (∫ z, heatKernel h (y-z) ∂μ.toMeasure)

theorem interval_test {y h k : ℝ} (hh : 0 < h) :
    Test (intervalTest y h k) (h^(-(k+1/2))) := by
  unfold intervalTest
  refine ⟨measurable_const.indicator measurableSet_ball,?_,?_⟩
  · intro x
    exact indicator_nonneg (fun _ _ => Real.rpow_nonneg hh.le _) x
  · intro x
    by_cases hx : x ∈ Metric.ball y (Real.sqrt h)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]; positivity

theorem lower_tail_laplace {f : ℝ → ℝ} {L : ℝ} (hf : Test f L)
    (P : Terminal) (μ : State) [IsProbabilityMeasure (P μ)] (t : ℝ) :
    value P f μ ≤ (P μ).real {η | obs f η < t} + exp (-t) := by
  let A := {η | obs f η < t}
  have ma : MeasurableSet A := measurableSet_lt hf.obs_meas measurable_const
  have hi := (integrable_const (μ := P μ) (1:ℝ)).indicator ma
  have hj := integrable_const (μ := P μ) (exp (-t))
  refine (integral_mono (hf.payoff_int (P μ)) (hi.add hj) ?_).trans_eq ?_
  · intro η
    by_cases h : η ∈ A
    · simp only [Pi.add_apply,indicator_of_mem h]
      exact (hf.payoff_le _).trans (le_add_of_nonneg_right (exp_pos _).le)
    · simp only [Pi.add_apply,indicator_of_notMem h,zero_add]
      exact exp_le_exp.mpr (neg_le_neg (le_of_not_gt h))
  · simp only [Pi.add_apply]
    rw [integral_add hi hj,integral_indicator ma,setIntegral_const,smul_eq_mul,mul_one]
    simp [A]

theorem polynomial_envelope {b q p : ℝ} (hb : 0 < b) (hq : 0 < q) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 ≤ u →
      exp (-b * u^q) ≤ C * (1+u)^(-p) := by
  obtain ⟨M,hM⟩ := Local18.exp_power_cut hb hq p
  let R := max 1 M
  have hR : 1 ≤ R := le_max_left ..
  have hR' : 0 < R := by linarith
  refine ⟨max ((1+R)^p) ((2:ℝ)^p),by positivity,?_⟩
  intro u hu
  rw [Real.rpow_neg (by positivity : 0 ≤ 1+u),← div_eq_mul_inv,
    le_div_iff₀ (by positivity : 0 < (1+u)^p)]
  rcases le_total u R with hs | hs
  · have hx := exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (Real.rpow_nonneg hu q))
    exact (mul_le_of_le_one_left (by positivity) hx).trans
      ((Real.rpow_le_rpow (by positivity : 0 ≤ 1+u) (by linarith : 1+u ≤ 1+R) hp.le).trans
        (le_max_left ..))
  · have hm := hM u ((le_max_right _ _).trans hs) (hR'.trans_le hs)
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity : 0 ≤ 1+u)
      (by linarith : 1+u ≤ 2*u) hp.le) (exp_pos _).le).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hu]
    calc
      _ = (2:ℝ)^p * (u^p * exp (-b * u^q)) := by ring
      _ ≤ _ := (mul_le_of_le_one_right (by positivity) hm).trans (le_max_right ..)

theorem ordinary_interval_bound {c c₀ C γ p : ℝ} (hc : 0 < c) (h₀ : 0 < c₀)
    (hC : 0 < C) (hg : γ < 1) (hp : 0 < p) :
    ∃ B : ℝ, 0 < B ∧ ∀ (P : Terminal) (μ : State), IsProbabilityMeasure (P μ) →
      ∀ (y h k : ℝ), 0 < h →
      (P μ).real {η | obs (intervalTest y h k) η < c₀ * heatLevel y h k μ} ≤
        C * exp (-c * (heatLevel y h k μ)^(1-γ)) →
      value P (intervalTest y h k) μ ≤ B * (1+heatLevel y h k μ)^(-p) := by
  obtain ⟨B,hB,b⟩ := polynomial_envelope hc (sub_pos.mpr hg) hp
  obtain ⟨A,hA,a⟩ := polynomial_envelope h₀ (by norm_num : (0:ℝ) < 1) hp
  refine ⟨C*B+A,by positivity,?_⟩
  intro P μ hprob y h k hh ht
  letI := hprob
  have hu : 0 ≤ heatLevel y h k μ := mul_nonneg (Real.rpow_nonneg hh.le _)
    (integral_nonneg fun _ => (heatKernel_pos hh _).le)
  have ha := a _ hu
  rw [Real.rpow_one,neg_mul] at ha
  refine (lower_tail_laplace (interval_test hh) P μ (c₀*heatLevel y h k μ)).trans ?_
  rw [add_mul,mul_assoc]
  exact add_le_add (ht.trans (mul_le_mul_of_nonneg_left (b _ hu) hC.le)) ha

section Bias

variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]

def tilted (P : Measure Ω) (R : Ω → ℝ) := P.withDensity (fun ω => ENNReal.ofReal (R ω))

theorem tilted_event {R : Ω → ℝ} (hR : Measurable R) (hn : 0 ≤ᵐ[P] R)
    {E : Set Ω} (he : MeasurableSet E) (g : Ω → ℝ) :
    (∫ ω in E, g ω ∂tilted P R) = ∫ ω in E, (R * g) ω ∂P := by
  unfold tilted
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hR.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) g he]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hn] with ω h
  rw [ENNReal.toReal_ofReal h,smul_eq_mul,Pi.mul_apply]

theorem tilted_conditional {R g b : Ω → ℝ} {A : ℝ} (hG : G ≤ m)
    (hR : Measurable R) (hn : 0 ≤ᵐ[P] R) (hi : Integrable R P)
    [IsProbabilityMeasure (tilted P R)] (mg : Measurable g) (mb : Measurable[G] b)
    (bg : ∀ ω, ‖g ω‖ ≤ 1) (bb : ∀ ω, ‖b ω‖ ≤ A)
    (h : P[R*g | G] ≤ᵐ[P] P[R | G] * b) :
    (tilted P R)[g | G] ≤ᵐ[tilted P R] b := by
  have ig : Integrable (R*g) P := hi.mul_bdd mg.aestronglyMeasurable (ae_of_all _ bg)
  have ib : Integrable (R*b) P := hi.mul_bdd
    (mb.mono hG le_rfl).aestronglyMeasurable (ae_of_all _ bb)
  have hb := condExp_mul_of_stronglyMeasurable_right mb.stronglyMeasurable ib hi
  have hh : P[R*g | G] ≤ᵐ[P] P[R*b | G] := by
    filter_upwards [h,hb] with ω h' he using h'.trans_eq he.symm
  refine Local18.Backward.cond_of_events hG
    (.of_bound mg.aestronglyMeasurable 1 (ae_of_all _ bg))
    (.of_bound (mb.mono hG le_rfl).aestronglyMeasurable A (ae_of_all _ bb)) mb ?_
  intro E he
  rw [tilted_event hR hn (hG _ he),tilted_event hR hn (hG _ he),
    ← setIntegral_condExp hG ig he,← setIntegral_condExp hG ib he]
  exact integral_mono_ae integrable_condExp.integrableOn integrable_condExp.integrableOn
    (ae_restrict_of_ae hh)

def pairCost (J : State → State → Measure (State × State)) (f : ℝ → ℝ) (μ ν : State) :=
  ∫ p, (mass p.1 - mass p.2) * payoff f p.2 ∂J μ ν

/-- Y₀,Y₁ are the lower state at the cut and at the terminal time. ν is
the increment state at the cut. The density R is the actual terminal mass
difference divided by d. The event identities are explicit restart inputs. -/
theorem biased_terminal_interval_laplace
    {c c₀ C γ p : ℝ} (hc : 0 < c) (h₀ : 0 < c₀) (hC : 0 < C)
    (hg : γ < 1) (hp : 0 < p) :
    ∃ B : ℝ, 0 < B ∧ ∀ (y h k d : ℝ), 0 < h → 0 < d →
    ∀ (Q : Terminal) (J : State → State → Measure (State × State)),
    (∀ μ, IsProbabilityMeasure (Q μ)) →
    (∀ μ, (Q μ).real {η | obs (intervalTest y h k) η < c₀*heatLevel y h k μ} ≤
      C * exp (-c*(heatLevel y h k μ)^(1-γ))) →
    (∀ μ ν, pairCost J (intervalTest y h k) μ ν ≤ mass ν * value Q (intervalTest y h k) μ) →
    ∀ (R : Ω → ℝ) (Y₀ Y₁ ν : Ω → State), G ≤ m → Measurable R → 0 ≤ᵐ[P] R →
    Integrable R P → IsProbabilityMeasure (tilted P R) → Measurable Y₁ →
    Measurable[G] (fun ω => heatLevel y h k (Y₀ ω)) →
    (P[R | G] =ᵐ[P] fun ω => mass (ν ω) / d) →
    (P[R * (fun ω => payoff (intervalTest y h k) (Y₁ ω)) | G] =ᵐ[P]
      fun ω => pairCost J (intervalTest y h k) (Y₀ ω) (ν ω) / d) →
    (tilted P R)[fun ω => payoff (intervalTest y h k) (Y₁ ω) | G] ≤ᵐ[tilted P R]
      (fun ω => B * (1+heatLevel y h k (Y₀ ω))^(-p)) := by
  obtain ⟨B,hB,H⟩ := ordinary_interval_bound hc h₀ hC hg hp
  refine ⟨B,hB,?_⟩
  intro y h k d hh hd Q J hq ht ho R Y₀ Y₁ ν hG hR hn hi hpr hy hu hm hr
  letI := hpr
  have hf := interval_test (y := y) (k := k) hh
  refine tilted_conditional (A := B) hG hR hn hi
    (hf.obs_meas.neg.exp.comp hy) (by fun_prop) ?_ ?_ ?_
  · intro ω
    rw [payoff,Real.norm_of_nonneg (exp_pos _).le]
    exact hf.payoff_le _
  · intro ω
    have hx : 0 ≤ heatLevel y h k (Y₀ ω) := mul_nonneg (Real.rpow_nonneg hh.le _)
      (integral_nonneg fun _ => (heatKernel_pos hh _).le)
    rw [Real.norm_of_nonneg (by positivity)]
    apply mul_le_of_le_one_right hB.le
    rw [Real.rpow_neg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) hp.le)
  · filter_upwards [hm,hr] with ω hm' hr'
    rw [Pi.mul_apply, hm',hr',div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((ho _ _).trans (mul_le_mul_of_nonneg_left
      (H Q _ (hq _) y h k hh (ht _)) (mass_nonneg _))) hd.le

end Bias
end Unified.Laplace30
