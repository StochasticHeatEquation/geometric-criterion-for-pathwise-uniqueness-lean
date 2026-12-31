import Unified.Theory08.PrimitiveStable
import Unified.Theory08.StateNoise
import Unified.BetaInversion.Substitution
import Mathlib.Analysis.Calculus.ParametricIntegral

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Unified.DotTakeover.RSV

open Unified.Theory08
open Unified.BetaInversion (betaKernel betaKernel_integrable betaKernel_nonneg)

set_option maxHeartbeats 800000

/- The positive half-line is essential. We impose no regularity at zero. -/
structure BoundedOnPos (B : ℝ → ℝ) : Prop where
  cont : ContinuousOn B (Ioi 0)
  bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x > 0, ‖B x‖ ≤ M

structure EulerC1 (B : ℝ → ℝ) : Prop where
  base : BoundedOnPos B
  diff : ∀ x > 0, DifferentiableAt ℝ B x
  first : BoundedOnPos (delta B)

variable {p i z : ℝ} {B : ℝ → ℝ}

theorem log_jets (hb : ContDiffOn ℝ 2 B (Ioi 0)) (hl : LogBounds B) :
    EulerC1 B ∧ EulerC1 (delta B) ∧
    (∀ x > 0, DifferentiableAt ℝ (deriv B) x) := by
  have h := (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mp hb
  have h' := (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).mp h.2.2
  have hd (x : ℝ) (hx : 0 < x) := h'.1.differentiableAt (Ioi_mem_nhds hx)
  have he (x : ℝ) (hx : 0 < x) : delta (delta B) x = delta2 B x :=
    delta_twice (hd x hx)
  obtain ⟨M,hm⟩ := hl
  have hM : 0 ≤ M := (abs_nonneg _).trans (hm 1 zero_lt_one).1
  have h0 : BoundedOnPos B :=
    ⟨hb.continuousOn, M, hM, fun x hx => by rw [Real.norm_eq_abs]; exact (hm x hx).1⟩
  have h1 : BoundedOnPos (delta B) :=
    ⟨continuousOn_id.mul h.2.2.continuousOn, M, hM,
      fun x hx => by rw [Real.norm_eq_abs]; exact (hm x hx).2.1⟩
  have h2 : BoundedOnPos (delta (delta B)) := by
    refine ⟨?_, M, hM, fun x hx => ?_⟩
    · have hc : ContinuousOn (delta2 B) (Ioi 0) :=
        h1.cont.add ((continuousOn_id.pow 2).mul h'.2.2.continuousOn)
      exact hc.congr (fun x hx => he x hx)
    · rw [Real.norm_eq_abs, he x hx]
      exact (hm x hx).2.2
  exact ⟨⟨h0, fun x hx => h.1.differentiableAt (Ioi_mem_nhds hx), h1⟩,
    ⟨h1, fun x hx => (differentiableAt_id (𝕜 := ℝ)).mul (hd x hx), h2⟩, hd⟩

/-- Unnormalised integrand at order i. Only the stable branch uses it. -/
def integrand (p i : ℝ) (B : ℝ → ℝ) (z y : ℝ) :=
  betaKernel (p+i) (1-p) y * B (z/y)

def T (p i : ℝ) (B : ℝ → ℝ) (z : ℝ) :=
  (Real.Gamma (1-p))⁻¹ * ∫ y in Ioo 0 1, integrand p i B z y

/-- The actual T₀ of the statement, including the nonsingular endpoint. -/
def T₀ (p : ℝ) (B : ℝ → ℝ) : ℝ → ℝ :=
  if p = 1 then B else T p 0 B

theorem T_formula (p i : ℝ) (B : ℝ → ℝ) (z : ℝ) :
    T p i B z = (Real.Gamma (1-p))⁻¹ *
      ∫ y in Ioo 0 1, y ^ (p+i-1) * (1-y) ^ (-p) * B (z/y) := by
  simp only [T, integrand, betaKernel, show 1-p-1 = -p by ring]

theorem T₀_eq_beta (hp : p < 1) (B : ℝ → ℝ) :
    T₀ p B = Unified.BetaInversion.T0 p B := by
  funext x
  simp only [T₀, ite_eq_right hp.ne, T, integrand, add_zero, Unified.BetaInversion.T0]

@[simp] theorem T₀_one (B : ℝ → ℝ) : T₀ 1 B = B := by simp [T₀]

theorem integrand_int (hp : 0 < p) (hp1 : p < 1) (hi : 0 ≤ i)
    (hz : 0 < z) (hb : BoundedOnPos B) :
    IntegrableOn (integrand p i B z) (Ioo 0 1) := by
  obtain ⟨M, _, hM⟩ := hb.bound
  have hK := betaKernel_integrable (add_pos_of_pos_of_nonneg hp hi) (sub_pos.mpr hp1)
  have hmeas : Measurable (betaKernel (p+i) (1-p)) := by unfold betaKernel; fun_prop
  have hc : ContinuousOn (fun y => B (z/y)) (Ioo (0:ℝ) 1) :=
    hb.cont.comp (continuousOn_const.div continuousOn_id (fun y hy => hy.1.ne'))
      (fun y hy => div_pos hz hy.1)
  refine (hK.integrable.mul_const M).mono'
    (hmeas.aestronglyMeasurable.mul (hc.aestronglyMeasurable measurableSet_Ioo)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  have hk := betaKernel_nonneg (p+i) (1-p) hy
  change ‖betaKernel (p+i) (1-p) y * B (z/y)‖ ≤ betaKernel (p+i) (1-p) y * M
  rw [norm_mul, Real.norm_of_nonneg hk]
  exact mul_le_mul_of_nonneg_left (hM _ (div_pos hz hy.1)) hk

theorem deriv_T (hp : 0 < p) (hp1 : p < 1) (hi : 0 ≤ i)
    (hz : 0 < z) (hb : EulerC1 B) :
    HasDerivAt (T p i B) (T p i (delta B) z / z) z := by
  let F := integrand p i B
  let F' := fun w y => integrand p i (delta B) w y / w
  let k := betaKernel (p+i) (1-p)
  obtain ⟨M,hM,hbound⟩ := hb.first.bound
  have hiK := betaKernel_integrable (add_pos_of_pos_of_nonneg hp hi) (sub_pos.mpr hp1)
  have hhalf : 0 < z/2 := by positivity
  have hF : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) (volume.restrict (Ioo 0 1)) := by
    filter_upwards [Ioi_mem_nhds hz] with w hw
    exact (integrand_int hp hp1 hi hw hb.base).aestronglyMeasurable
  have hF' : Integrable (F' z) (volume.restrict (Ioo 0 1)) :=
    (integrand_int hp hp1 hi hz hb.first).integrable.div_const z
  have hdom : ∀ᵐ y : ℝ ∂volume.restrict (Ioo 0 1),
      ∀ w ∈ Ioi (z/2), ‖F' w y‖ ≤ k y * (M/(z/2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    intro w hw
    have hw0 : 0 < w := hhalf.trans hw
    have hk : 0 ≤ k y := betaKernel_nonneg _ _ hy
    change ‖k y * delta B (w/y) / w‖ ≤ _
    rw [norm_div, norm_mul, Real.norm_of_nonneg hk, Real.norm_of_nonneg hw0.le, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div₀ hM (hbound _ (div_pos hw0 hy.1)) hhalf (le_of_lt hw)) hk
  have hder : ∀ᵐ y : ℝ ∂volume.restrict (Ioo 0 1),
      ∀ w ∈ Ioi (z/2), HasDerivAt (fun v => F v y) (F' w y) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    intro w hw
    have hw0 : 0 < w := hhalf.trans hw
    have hd := (hb.diff _ (div_pos hw0 hy.1)).hasDerivAt.comp w
      ((hasDerivAt_id' w).div_const y)
    have he : F' w y = k y * (deriv B (w/y) * (1/y)) := by
      dsimp only [F', integrand, delta, k]
      field_simp [hy.1.ne', hw0.ne']
    rw [he]
    exact hd.const_mul (k y)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (s := Ioi (z/2)) (bound := fun y => k y * (M/(z/2)))
    (Ioi_mem_nhds (by linarith : z/2 < z)) hF
    (integrand_int hp hp1 hi hz hb.base).integrable hF'.aestronglyMeasurable
    hdom (hiK.integrable.mul_const _) hder).2
  have hh := hd.const_mul (Real.Gamma (1-p))⁻¹
  dsimp only [F', F] at hh
  rw [integral_div, ← mul_div_assoc] at hh
  exact hh

theorem delta_T (hp : 0 < p) (hp1 : p < 1) (hi : 0 ≤ i)
    (hz : 0 < z) (hb : EulerC1 B) :
    delta (T p i B) z = T p i (delta B) z := by
  rw [delta, (deriv_T hp hp1 hi hz hb).deriv, mul_div_cancel₀ _ hz.ne']

theorem delta_delta_T (hp : 0 < p) (hp1 : p < 1) (hi : 0 ≤ i)
    (hz : 0 < z) (hb : EulerC1 B) (hd : EulerC1 (delta B)) :
    delta (delta (T p i B)) z = T p i (delta (delta B)) z := by
  have he : delta (T p i B) =ᶠ[𝓝 z] T p i (delta B) := by
    filter_upwards [Ioi_mem_nhds hz] with x hx
    exact delta_T hp hp1 hi hx hb
  exact (congrArg (z * ·) he.deriv_eq).trans (delta_T hp hp1 hi hz hd)

end Unified.DotTakeover.RSV
