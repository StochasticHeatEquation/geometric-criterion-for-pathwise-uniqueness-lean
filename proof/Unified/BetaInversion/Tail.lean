import Unified.BetaInversion.Fubini
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace Unified.BetaInversion
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal Topology

/-- Bounded C¹ on the positive half-line with bounded Euler derivative. No regularity
at zero or negative arguments is required. -/
structure BoundedEulerC1 (B : ℝ → ℝ) : Prop where
  continuous : ContinuousOn B (Ioi 0)
  differentiable : ∀ x > 0, DifferentiableAt ℝ B x
  derivative_continuous : ContinuousOn (deriv B) (Ioi 0)
  bounds : ∃ M : ℝ, 0 ≤ M ∧ ∀ x > 0, ‖B x‖ ≤ M ∧ ‖x * deriv B x‖ ≤ M

noncomputable def tailG (p : ℝ) (B : ℝ → ℝ) :=
  (Ioi (0:ℝ)).piecewise (fun w => (p*B w-w*deriv B w)/w^(p+1)) (fun _ => 0)

theorem tailG_eq {p : ℝ} {B : ℝ → ℝ} {w : ℝ} (hw : 0 < w) :
    tailG p B w = (p*B w-w*deriv B w)/w^(p+1) := by
  simp [tailG, hw]

theorem tailG_measurable {p : ℝ} {B : ℝ → ℝ} (hB : BoundedEulerC1 B) :
    Measurable (tailG p B) := by
  unfold tailG
  apply ContinuousOn.measurable_piecewise _ continuousOn_const measurableSet_Ioi
  apply (continuousOn_const.mul hB.continuous |>.sub (continuousOn_id.mul hB.derivative_continuous)).div
  · exact fun x hx => (Real.continuousAt_rpow_const x (p+1) (Or.inl (mem_Ioi.mp hx).ne')).continuousWithinAt
  · exact fun x hx => (Real.rpow_pos_of_pos (mem_Ioi.mp hx) _).ne'

theorem tailG_integrable {p z : ℝ} (hp : 0 < p) (hz : 0 < z)
    {B : ℝ → ℝ} (hB : BoundedEulerC1 B) :
    IntegrableOn (tailG p B) (Ioi z) := by
  obtain ⟨M,hM,hbound⟩ := hB.bounds
  have hpow : IntegrableOn (fun w : ℝ => w^(-p-1)) (Ioi z) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hz
  apply (hpow.const_mul ((p+1)*M)).mono' (tailG_measurable hB).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
  have hw0 : 0 < w := hz.trans hw
  obtain ⟨h1,h2⟩ := hbound w hw0
  rw [tailG_eq hw0, norm_div, Real.norm_of_nonneg (Real.rpow_nonneg hw0.le _)]
  have hnum : ‖p*B w - w*deriv B w‖ ≤ (p+1)*M := by
    calc
      _ ≤ ‖p*B w‖ + ‖w*deriv B w‖ := norm_sub_le _ _
      _ ≤ p*M + M := by rw [norm_mul,Real.norm_of_nonneg hp.le]; gcongr
      _ = _ := by ring
  rw [show -p-1 = -(p+1) by ring, Real.rpow_neg hw0.le]
  exact div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hw0.le _)

theorem weightedB_tendsto {p : ℝ} (hp : 0 < p) {B : ℝ → ℝ} (hB : BoundedEulerC1 B) :
    Tendsto (fun w : ℝ => w^(-p)*B w) atTop (𝓝 0) := by
  obtain ⟨M,hM,hbound⟩ := hB.bounds
  have hlim : Tendsto (fun w : ℝ => w^(-p)*M) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hp).mul_const M
  have hlim' : Tendsto (fun w : ℝ => -(w^(-p)*M)) atTop (𝓝 0) := by simpa using hlim.neg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim' hlim
  · filter_upwards [Ioi_mem_atTop (0:ℝ)] with w hw
    have h := (hbound w hw).1
    rw [Real.norm_eq_abs,abs_le] at h
    nlinarith [mul_le_mul_of_nonneg_left h.1 (Real.rpow_nonneg hw.le (-p))]
  · filter_upwards [Ioi_mem_atTop (0:ℝ)] with w hw
    have h := (hbound w hw).1
    rw [Real.norm_eq_abs,abs_le] at h
    exact mul_le_mul_of_nonneg_left h.2 (Real.rpow_nonneg hw.le (-p))

theorem tailG_integral {p z : ℝ} (hp : 0 < p) (hz : 0 < z)
    {B : ℝ → ℝ} (hB : BoundedEulerC1 B) :
    (∫ w in Ioi z, tailG p B w) = z^(-p) * B z := by
  have hd : ∀ w ∈ Ici z, HasDerivAt (fun w => w^(-p)*B w) (-(tailG p B w)) w := by
    intro w hw
    have hw0 : 0 < w := hz.trans_le hw
    have hh := (Real.hasDerivAt_rpow_const (p := -p) (Or.inl hw0.ne')).mul ((hB.differentiable w hw0).hasDerivAt)
    convert hh using 1
    rw [tailG_eq hw0, show -p-1 = -(p+1) by ring, Real.rpow_neg hw0.le]
    have hpow : w ^ (-p) = (w^(p+1))⁻¹ * w := by
      rw [← Real.rpow_neg hw0.le, show (-(p+1):ℝ) = -p-1 by ring]
      calc
        _ = w^(-p) := rfl
        _ = w^(-p-1)*w := by rw [show w^(-p-1)*w = w^(-p-1)*w^(1:ℝ) by rw [Real.rpow_one], ← Real.rpow_add hw0]; congr 1; ring
    rw [hpow]
    ring
  have ht := integral_Ioi_of_hasDerivAt_of_tendsto' hd ((tailG_integrable hp hz hB).neg) (weightedB_tendsto hp hB)
  rw [integral_neg,zero_sub] at ht
  exact neg_inj.mp ht

end Unified.BetaInversion
