import Unified.Hit27.HitComparison27
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
open MeasureTheory Filter Set Real SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.Hit27
open Laplace30
open Unified.Local17.Physical (powerIndex)
universe w

variable {u v R x b C C₁ M ε k a α γ : ℝ} {T : Terminal}

def InsideError (T : Terminal) (x R u b v a C ε : ℝ) : Prop :=
  ∀ S : State, 1 - value T (test x R u b) (S.restrict (Metric.ball x (R*√u))) ≤
    C * v^(-a) * mass (S.restrict (Metric.ball x (R*√u))) + ε

theorem inside_support (S : State) (hx : |x| ≤ 2) (R u : ℝ) :
    S.restrict (Metric.ball x (R*√u)) (Metric.closedBall 0 (2 + R*√u))ᶜ = 0 := by
  have hs : Metric.ball x (R*√u) ⊆ Metric.closedBall 0 (2+R*√u) := by
    intro y hy
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]
    rw [Metric.mem_ball,Real.dist_eq] at hy
    have h := abs_add_le (y-x) x
    rw [sub_add_cancel] at h
    linarith
  have he : (Metric.closedBall 0 (2 + R*√u))ᶜ ∩ Metric.ball x (R*√u) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun _ h => h.1 (hs h.2))
  rw [FiniteMeasure.restrict_apply _ _ measurableSet_closedBall.compl,he]
  simp

/-- A single remainder works simultaneously for every centre and every
    deterministic time in the finite list. No product inequality is used. -/
theorem compact_grid (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u R b : ℝ), 0 < u →
      ∀ (J : ℕ) (v : Fin J → ℝ), (∀ i, 0 < v i) →
      ∀ (Q : Fin J → ℕ → Terminal), (∀ i n μ, IsProbabilityMeasure (Q i n μ)) →
      (∀ i, PowerLimit.{w} (Q i) α γ (v i)) →
      ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ∀ i, ∀ x : ℝ, |x| ≤ 2 →
          InsideError (Q i n) x R u b (v i) (powerIndex α γ+1/2) C (e n) := by
  obtain ⟨C,_,H⟩ := compact_laplace_loss.{w} ha hg
  refine ⟨max 1 C,le_max_left ..,?_⟩
  intro u R b hu J v hv Q hp hlim
  let a := powerIndex α γ+1/2
  let K := Metric.closedBall (0:ℝ) (2+R*√u)
  refine vanishing_error (D := fun n ε => ∀ i, ∀ x : ℝ, |x| ≤ 2 →
    InsideError (Q i n) x R u b (v i) a (max 1 C) ε) ?_
  intro ε hε
  apply Filter.eventually_all.mpr
  intro i
  filter_upwards [H (v i) (hv i) (Q i) (hp i) (hlim i) K (isCompact_closedBall ..)
    (((u^b)^2)⁻¹) ε hε] with n hn
  intro x hx S
  let μ := S.restrict (Metric.ball x (R*√u))
  have hpos := hv i
  by_cases ht : mass μ ≤ (v i)^a
  · have h := hn μ (inside_support S hx R u) ht _ (test_ok hu x R b)
    exact h.trans (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) C)
        (rpow_nonneg hpos.le (-a))) (mass_nonneg μ)) le_rfl)
  have hm : 1 ≤ (v i)^(-a) * mass μ := by
    rw [Real.rpow_neg hpos.le,inv_mul_eq_div]
    exact (one_le_div (by positivity)).mpr (le_of_not_ge ht)
  have h1 := one_le_mul_of_one_le_of_one_le (le_max_left (1:ℝ) C) hm
  rw [← mul_assoc] at h1
  exact (sub_le_self _ (value_nn _ _ _)).trans (h1.trans (le_add_of_nonneg_right hε.le))

theorem inside_mass {Y Z : State}
    (hi : Y.toMeasure.real (Metric.ball x (R*√u)) ≤ C₁*u^b)
    (hz : mass Z ≤ u^b) :
    mass ((Y+Z).restrict (Metric.ball x (R*√u))) ≤ (C₁+1)*u^b := by
  rw [mass,FiniteMeasure.restrict_measure_eq,measureReal_restrict_apply_univ,
    FiniteMeasure.toMeasure_add,measureReal_add_apply,add_mul,one_mul]
  exact add_le_add hi ((measureReal_mono (subset_univ _)).trans hz)

theorem scaled_peak (hu : 0 < u) (hu1 : u ≤ 1) (x : ℝ) :
    u * heatKernel (2*u) x ≤ 1 := by
  have hp : 0 < 2*u := by positivity
  refine (mul_le_mul_of_nonneg_left (heatKernel_le_at_zero hp x) hu.le).trans ?_
  simp only [heatKernel,if_pos hp,zero_pow (by decide : 2 ≠ 0),neg_zero,
    zero_div,exp_zero,mul_one,← div_eq_mul_inv]
  rw [div_le_one (by positivity),Real.le_sqrt' hu]
  nlinarith [mul_le_mul_of_nonneg_left hu1 hu.le,
    mul_le_mul_of_nonneg_right pi_gt_three.le hu.le]

theorem scaled_start (hu : 0 < u) (hu1 : u ≤ 1) (hk : 0 ≤ k) (hb : 0 ≤ b)
    (hc : 0 ≤ C₁) (Y Z : State) (hy : HeatStart.evolve Y (2*u) x ≤ C₁*u^k)
    (hz : mass Z ≤ u^b) :
    u * HeatStart.evolve (Y+Z) (2*u) x ≤ C₁+1 := by
  have hp : 0 < 2*u := by positivity
  have hY : u * HeatStart.evolve Y (2*u) x ≤ C₁ :=
    (mul_le_of_le_one_left (HeatStart.nonneg _ _ _) hu1).trans
      (hy.trans (mul_le_of_le_one_right hc (rpow_le_one hu.le hu1 hk)))
  have hZ : u * HeatStart.evolve Z (2*u) x ≤ 1 := by
    unfold HeatStart.evolve
    rw [← integral_const_mul]
    refine (integral_mono ((HeatStart.slice_integrable Z hp x).const_mul u)
      (integrable_const (1:ℝ)) (fun y => scaled_peak hu hu1 (x-y))).trans ?_
    rw [integral_const,smul_eq_mul,mul_one]
    exact hz.trans (rpow_le_one hu.le hu1 hb)
  unfold HeatStart.evolve
  rw [FiniteMeasure.toMeasure_add,integral_add_measure
    (HeatStart.slice_integrable Y hp x) (HeatStart.slice_integrable Z hp x),mul_add]
  exact add_le_add hY hZ

theorem exterior_mean (hu : 0 < u) (hu1 : u ≤ 1) (hl : 7 ≤ |log u|)
    (hk : 0 ≤ k) (hb : 0 ≤ b) (hv : 0 < v) (hv' : v ≤ 2*lag u)
    (hR : 8 ≤ R) (hc : 0 ≤ C₁) (Y Z : State)
    (hy : HeatStart.evolve Y (2*u) x ≤ C₁*u^k) (hz : mass Z ≤ u^b) (M : ℝ) :
    (∫ y, smooth v (test x R u b) y ∂((Y+Z).restrict (Metric.ball x (R*√u))ᶜ).toMeasure) ≤
      outsideRate b (M+1) (C₁+1) * u^M := by
  let B := Metric.ball x (R*√u)
  let S := Y+Z
  let f := test x R u b
  let A := 2 * √(4*π) * exp ((M+1+2*b)^2)
  have hA : 0 ≤ A := by unfold A; positivity
  have hh := HeatStart.slice_integrable S (by positivity : 0 < 2*u) x
  have h : (∫ y in Bᶜ, heatKernel (2*u) (x-y) ∂S.toMeasure) ≤
      HeatStart.evolve S (2*u) x :=
    integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun y => heatKernel_nonneg _ _) hh
  have lower : 0 ≤ᵐ[S.toMeasure.restrict Bᶜ] smooth v f :=
    ae_of_all _ fun y => integral_nonneg fun z =>
      mul_nonneg (heatKernel_nonneg _ _) ((test_ok hu x R b).nonneg _)
  have upper : smooth v f ≤ᵐ[S.toMeasure.restrict Bᶜ]
      fun y => A * u^(M+1) * heatKernel (2*u) (x-y) := by
    filter_upwards [ae_restrict_mem (μ:=S.toMeasure) (show MeasurableSet Bᶜ from
      measurableSet_ball.compl)] with y hB
    exact outside hu hu1 hl hv hv' hR hB b (M+1)
  refine (integral_mono_of_nonneg lower (hh.integrableOn.const_mul (A*u^(M+1))) upper).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ A * u^(M+1))).trans ?_
  have hh' := mul_le_mul_of_nonneg_left (scaled_start hu hu1 hk hb hc Y Z hy hz)
    (by positivity : 0 ≤ A*u^M)
  change A*u^(M+1)*HeatStart.evolve (Y+Z) (2*u) x ≤ A*(C₁+1)*u^M
  rw [Real.rpow_add hu,Real.rpow_one]
  convert hh' using 1 <;> ring

theorem deterministic_compact (hu : 0 < u) (hu1 : u ≤ 1) (hl : 7 ≤ |log u|)
    (hk : 0 ≤ k) (hb : 0 ≤ b) (ha : 0 ≤ a) (hv : lag u ≤ v) (hv' : v ≤ 2*lag u)
    (hR : 8 ≤ R) (hc : 0 ≤ C₁) (hC : 0 ≤ C)
    (hs : InsideError T x R u b v a C ε)
    (hcomp : ExteriorComparison T (test x R u b) v)
    (Y Z : State) (hy : HeatStart.evolve Y (2*u) x ≤ C₁*u^k)
    (hi : Y.toMeasure.real (Metric.ball x (R*√u)) ≤ C₁*u^b)
    (hz : mass Z ≤ u^b) (M : ℝ) :
    1 - value T (test x R u b) (Y+Z) ≤
      (C*(C₁+1))*u^b*(lag u)^(-a) + outsideRate b (M+1) (C₁+1)*u^M + ε := by
  let B := Metric.ball x (R*√u)
  let S := Y+Z
  let I := S.restrict B
  let O := S.restrict Bᶜ
  have he : I+O = Y+Z := by
    apply Subtype.ext
    exact Measure.restrict_add_restrict_compl measurableSet_ball
  have ht := lag_pos hu
  have hout := (hcomp I O).trans (exterior_mean hu hu1 hl hk hb (ht.trans_le hv)
    hv' hR hc Y Z hy hz M)
  rw [delta,he] at hout
  have hin : 1 - value T (test x R u b) I ≤ (C*(C₁+1))*u^b*(lag u)^(-a) + ε := by
    refine (hs S).trans (add_le_add ?_ le_rfl)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos ht hv (neg_nonpos.mpr ha)) hC) (inside_mass hi hz)
      (mass_nonneg I) (mul_nonneg hC (rpow_nonneg ht.le _))).trans_eq ?_
    ring
  linarith

end Unified.Hit27
