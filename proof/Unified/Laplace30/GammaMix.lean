import Unified.Laplace30.Integrate
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp

/-! Positive gamma mixture for a negative binomial series. The exponent b=0
is handled separately, so the transform also holds at q=1 then. -/

open MeasureTheory Real Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Unified.Laplace30

def pieceDensity (ξ p c z : ℝ) : ℝ :=
  c / Real.Gamma p * (z ^ (p-1) * exp (-(ξ*z))) / z^2

def piece (ξ p c : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0:ℝ))).withDensity
    (fun z => ENNReal.ofReal (pieceDensity ξ p c z))

theorem piece_support (ξ p c : ℝ) : ∀ᵐ z ∂piece ξ p c, 0 < z :=
  (withDensity_absolutelyContinuous _ _).ae_le
    (self_mem_ae_restrict measurableSet_Ioi)

theorem piece_transform {ξ p c r : ℝ} (h : 0 < r + ξ) (hp : 0 < p) (hc : 0 ≤ c) :
    (∫⁻ z, ENNReal.ofReal (curvature r z) ∂piece ξ p c) =
      ENNReal.ofReal (c * (r+ξ) ^ (-p)) := by
  have hg := Real.Gamma_pos_of_pos hp
  let f : ℝ → ℝ := fun z => z ^ (p-1) * exp (-((r+ξ)*z))
  have hf : (∫ z in Ioi (0:ℝ), f z) = (1 / (r+ξ)) ^ p * Real.Gamma p :=
    Real.integral_rpow_mul_exp_neg_mul_Ioi hp h
  have hi : Integrable f (volume.restrict (Ioi 0)) :=
    Integrable.of_integral_ne_zero (by rw [hf]; positivity)
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] f := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with z hz
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hz) _) (Real.exp_pos _).le
  unfold piece
  have hmd : Measurable (fun z => ENNReal.ofReal (pieceDensity ξ p c z)) := by
    unfold pieceDensity
    fun_prop
  have hmk : Measurable (fun z => ENNReal.ofReal (curvature r z)) := by
    unfold curvature
    fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul _ hmd hmk]
  calc
    _ = ∫⁻ z in Ioi (0:ℝ), ENNReal.ofReal (c / Real.Gamma p) *
        ENNReal.ofReal (f z) := by
      apply lintegral_congr_ae
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with z hz
      change 0 < z at hz
      have hd : 0 ≤ pieceDensity ξ p c z := by unfold pieceDensity; positivity
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul hd,
        ← ENNReal.ofReal_mul (div_nonneg hc hg.le)]
      congr 1
      unfold f pieceDensity curvature
      rw [show -((r + ξ) * z) = -(ξ*z) + -(r*z) by ring, Real.exp_add]
      field_simp
    _ = _ := by
      rw [lintegral_const_mul _ (show Measurable (fun z => ENNReal.ofReal (f z)) by unfold f; fun_prop),
        ← ofReal_integral_eq_lintegral_ofReal hi hn, hf,
        ← ENNReal.ofReal_mul (div_nonneg hc hg.le), one_div, ← Real.rpow_neg_eq_inv_rpow]
      congr 1
      field_simp

theorem multichoose_nonneg {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    0 ≤ Ring.multichoose b n := by
  have hh : 0 ≤ (ascPochhammer ℝ n).eval b := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_eval]
      exact mul_nonneg ih (add_nonneg hb (Nat.cast_nonneg n))
  have he := Ring.factorial_nsmul_multichoose_eq_ascPochhammer b n
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at he
  rw [← he] at hh
  exact nonneg_of_mul_nonneg_right hh (by positivity : 0 < (n.factorial : ℝ))

theorem binomial_sum {b q : ℝ} (hq : 0 ≤ q) (he : q < 1 ∨ b = 0) :
    HasSum (fun n : ℕ => Ring.multichoose b n * q ^ n) (1 / (1-q) ^ b) := by
  rcases he with h | rfl
  · have hm : q ∈ Metric.eball (0:ℝ) 1 := by
      rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball,
        Real.dist_eq, sub_zero, abs_of_nonneg hq]
      exact h
    simpa only [sub_zero, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul, Ring.multichoose_eq] using
      (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero b).hasSum_sub hm
  · have hz : HasSum (fun n : ℕ => Ring.multichoose (0:ℝ) n * q ^ n)
        (Ring.multichoose (0:ℝ) 0 * q ^ 0) := by
      apply hasSum_single 0
      intro n hn
      cases n with
      | zero => exact (hn rfl).elim
      | succ k => rw [Ring.multichoose_zero_succ, zero_mul]
    simpa only [Ring.multichoose_zero_right, pow_zero, one_mul, Real.rpow_zero, div_one]
      using hz

def mixture (ξ γ p b c : ℝ) : Measure ℝ :=
  Measure.sum fun n : ℕ =>
    piece ξ (p + γ * n) (c * Ring.multichoose b n * (ξ ^ γ) ^ n)

instance (ξ γ p b c : ℝ) : SFinite (mixture ξ γ p b c) := by
  unfold mixture piece
  infer_instance

theorem mixture_support (ξ γ p b c : ℝ) :
    ∀ᵐ z ∂mixture ξ γ p b c, 0 < z := by
  unfold mixture
  rw [Measure.ae_sum_iff]
  exact fun _ => piece_support _ _ _

theorem mixture_transform {ξ γ p b c r : ℝ} (hξ : 0 < ξ) (hγ : 0 < γ)
    (hp : 0 < p) (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 ≤ r) (he : 0 < r ∨ b = 0) :
    (∫⁻ z, ENNReal.ofReal (curvature r z) ∂mixture ξ γ p b c) =
    ENNReal.ofReal (c * (r+ξ) ^ (-p) * (1 / (1 - ξ^γ / (r+ξ)^γ)^b)) := by
  have hx := add_pos_of_nonneg_of_pos hr hξ
  let q := ξ^γ / (r+ξ)^γ
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q < 1 ∨ b = 0 := by
    rcases he with h | h
    · exact Or.inl ((div_lt_one (by positivity : 0 < (r+ξ)^γ)).mpr
        (Real.rpow_lt_rpow hξ.le (by linarith) hγ))
    · exact Or.inr h
  have H := (binomial_sum hq hq').mul_left (c * (r+ξ)^(-p))
  have hn (n : ℕ) : 0 ≤ c * (r+ξ)^(-p) * (Ring.multichoose b n * q^n) := by
    have hh := multichoose_nonneg hb n
    positivity
  unfold mixture
  rw [lintegral_sum_measure, ← H.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hn H.summable]
  apply tsum_congr
  intro n
  have hh := multichoose_nonneg hb n
  rw [piece_transform hx (by positivity) (by positivity)]
  congr 1
  unfold q
  rw [neg_add, Real.rpow_add hx, Real.rpow_neg hx.le (γ * n),
    Real.rpow_mul_natCast hx.le, div_pow, div_eq_mul_inv]
  ring

end Unified.Laplace30
