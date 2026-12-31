/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/SHEClosed/Conditional/MomentBound.lean. -/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

@[expose] public section
open MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace G17Closed.Conditional

def momentConstant (T k γ C D : ℝ) :=
  (1 + C * (T ^ k + T ^ (k * (1 - γ)))) * (1 + D)

theorem terminal_growth {s T k γ C D m : ℝ} (hs : 0 < s) (ht : s ≤ T)
    (hk : 0 < k) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hm : 0 ≤ m) (hb : m ≤ D * s ^ (-(1/2 : ℝ))) :
    m + C * (s ^ k + s ^ (k * (1 - γ)) * m ^ γ) ≤
      momentConstant T k γ C D * (1 + s ^ (-(1/2 : ℝ))) := by
  have ht0 := hs.trans_le ht
  have hmg : m ^ γ ≤ 1 + m := by
    rcases le_total m 1 with h|h
    · exact (Real.rpow_le_one hm h hg).trans (by linarith)
    · exact (Real.rpow_le_rpow_of_exponent_le h hg').trans (by rw [Real.rpow_one]; linarith)
  have hp := mul_nonneg hk.le (sub_nonneg.mpr hg')
  calc
    _ ≤ (1 + m) + C * (T ^ k * (1 + m) + T ^ (k * (1 - γ)) * (1 + m)) := by
      apply add_le_add (by linarith)
      apply mul_le_mul_of_nonneg_left _ hc
      apply add_le_add
      · exact (Real.rpow_le_rpow hs.le ht hk.le).trans
          (le_mul_of_one_le_right (by positivity) (by linarith))
      · exact mul_le_mul (Real.rpow_le_rpow hs.le ht hp) hmg (by positivity) (by positivity)
    _ = (1 + C * (T ^ k + T ^ (k * (1 - γ)))) * (1 + m) := by ring
    _ ≤ _ := by
      unfold momentConstant
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [Real.rpow_nonneg hs.le (-(1/2 : ℝ))]

theorem terminal_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (U : Ω → ℝ≥0) (hu : Measurable U)
    {s T k γ C D m q : ℝ} (hs : 0 < s) (ht : s ≤ T)
    (hk : 0 < k) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hm : 0 ≤ m) (hb : m ≤ D * s ^ (-(1/2 : ℝ))) (hq : 1 ≤ q)
    (hcenter : eLpNorm (fun ω => (U ω : ℝ) - m) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (C * (s ^ k + s ^ (k * (1 - γ)) * m ^ γ))) :
    (∫⁻ ω, (U ω : ℝ≥0∞) ^ q ∂P) ^ (1 / q : ℝ) ≤
      ENNReal.ofReal (momentConstant T k γ C D * (1 + s ^ (-(1/2 : ℝ)))) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hp := (ENNReal.ofReal_pos.mpr hq0).ne'
  have he := eLpNorm_add_le (μ := P) (f := fun _ => m) (g := fun ω => (U ω : ℝ) - m)
    (ENNReal.one_le_ofReal.mpr hq)
  rw [show (fun _ => m) + (fun ω => (U ω : ℝ) - m) = (fun ω => (U ω : ℝ)) by
        ext; simp, eLpNorm_const' m hp ENNReal.ofReal_ne_top, measure_univ, ENNReal.one_rpow,
      mul_one, Real.eNorm_of_nonneg hm,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := fun ω => (U ω : ℝ)) hp ENNReal.ofReal_ne_top
        (NNReal.continuous_coe.measurable.comp hu).aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le] at he
  simp only [Real.eNorm_of_nonneg (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal] at he
  apply he.trans
  refine (add_le_add le_rfl hcenter).trans ?_
  rw [← ENNReal.ofReal_add hm (by positivity)]
  exact ENNReal.ofReal_le_ofReal (terminal_growth hs ht hk hg hg' hc hd hm hb)

theorem stable_power {s j D : ℝ} {a : ℝ≥0∞} (hs : 0 < s) (hj : 0 < j) (hd : 0 ≤ D)
    (ha : a ^ (1 / j : ℝ) ≤ ENNReal.ofReal (D * (1 + s ^ (-(1/2 : ℝ))))) :
    a ≤ ENNReal.ofReal ((2 * D) ^ j * (1 + s ^ (-j / 2))) := by
  have h := ENNReal.rpow_le_rpow ha hj.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hj.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hj.le] at h
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  let x := s ^ (-(1/2 : ℝ))
  have hx : 0 ≤ x := by unfold x; positivity
  rw [show -j / 2 = -(1/2 : ℝ) * j by ring, Real.rpow_mul hs.le]
  rcases le_total x 1 with h1 | h1
  · exact (Real.rpow_le_rpow (by positivity)
      (show D * (1 + x) ≤ 2 * D by nlinarith) hj.le).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Real.rpow_nonneg hx j)))
  · have h2 := Real.rpow_le_rpow (by positivity : 0 ≤ D * (1 + x))
      (show D * (1 + x) ≤ 2 * D * x by nlinarith) hj.le
    rw [Real.mul_rpow (by positivity) hx] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))

end G17Closed.Conditional
