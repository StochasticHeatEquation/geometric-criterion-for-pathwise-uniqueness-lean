import Unified.Theory07.Weights

open Real MeasureTheory Filter
noncomputable section
namespace Unified.Theory07
variable {n z : ℝ → ℝ} {β p q τ a φ u : ℝ}

def powered (τ β z : ℝ) := z * (loss τ z)^β
def diag (n : ℝ → ℝ) := ∫ x, n x^2

theorem powered_integrable (hz : Moments n z) (ht : 0 < τ) (hβ : 0 ≤ β) :
    Integrable (fun x => n x * powered τ β (z x)) := by
  have hc : Continuous (loss τ) := by unfold loss cut; fun_prop
  have hm := (hc.measurable.comp_aemeasurable hz.meas.aemeasurable).pow_const β
  refine hz.first.mono' (hz.prob.integrable.aemeasurable.mul
    (hz.meas.aemeasurable.mul hm)).aestronglyMeasurable ?_
  filter_upwards [hz.prob.nonneg,hz.pos] with x hx hx'
  obtain ⟨h₁,h₂⟩ := loss_range ht hx'
  unfold powered
  rw [norm_eq_abs,abs_of_nonneg (mul_nonneg hx (mul_nonneg hx' (rpow_nonneg h₁ _)))]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hx' (rpow_le_one h₁ h₂ hβ)) hx

theorem avg_support (hz : Moments n z) (hβ : 0 ≤ β) (hbp : β ≤ p)
    (ht : 0 < τ) (hu : 0 < u) (hy : τ*u < 1) (hs : linSlope p (τ*u) ≤ 1) :
    linSlope p (τ*u) * avg n z - linOffset p (τ*u) u ≤ avg n (fun x => powered τ β (z x)) := by
  have hi := hz.first.const_mul (linSlope p (τ*u))
  have hj := hz.prob.integrable.const_mul (linOffset p (τ*u) u)
  unfold avg
  rw [← mul_one (linOffset p (τ*u) u), ← hz.prob.mass, ← integral_const_mul,
    ← integral_const_mul, ← integral_sub hi hj]
  apply integral_mono_ae (hi.sub hj) (powered_integrable hz ht hβ)
  filter_upwards [hz.prob.nonneg,hz.pos] with x hx hx'
  have h := mul_le_mul_of_nonneg_left (perturb_supporting_line hβ hbp ht hu hy hs hx') hx
  unfold powered
  simp only [Pi.sub_apply]
  linarith only [h]

/-- The second inequality of cert-powers, for the actual Gaussian weight. -/
theorem cert_powers_loss (hf : 0 < φ) (hn : Density n) (ht : 0 < τ)
    (ha : 0 ≤ a) (hq : 0 ≤ q) (hqb : q ≤ β) (hbp : β ≤ p) (hp : p ≤ 1/2) :
    φ * (a * avg n (fun x => powered τ β (zeta φ β n x)) - avg n gauss * Lzero a q p) ≤
      diag n - diag (truncation n (zeta φ β n) τ) := by
  have hz := zeta_moments hf hn (hq.trans hqb) (hbp.trans hp)
  have hm := (truncation_integrable hz ht).2
  have hi := (powered_integrable hz ht (hq.trans hqb)).const_mul a
  have hg : Integrable (fun x => n x * gauss x) := by
    refine hn.integrable.mul_bdd gauss_meas (c := 1) ?_
    exact Eventually.of_forall fun x => by
      rw [norm_eq_abs, abs_of_pos (gauss_bounds x).1]
      exact (gauss_bounds x).2
  have hj := hg.mul_const (Lzero a q p)
  have hk : Integrable (fun x => n x^2) := by simpa only [pow_two] using hn.square
  have hl := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
  unfold diag avg
  rw [← integral_const_mul a, ← integral_mul_const, ← integral_sub hi hj,
    ← integral_const_mul, ← integral_sub hk hl]
  apply integral_mono_ae ((hi.sub hj).const_mul φ) (hk.sub hl)
  filter_upwards [hn.nonneg] with x hx
  have h := mul_le_mul_of_nonneg_left (power_point hf hx ht ha hq hqb hbp hp) hx
  unfold powered truncation
  unfold loss at h ⊢
  simp only [Pi.sub_apply]
  linarith only [h]

#print axioms powered_integrable
#print axioms avg_support
#print axioms cert_powers_loss
#check cert_powers_loss
end Unified.Theory07
