import Unified.Theory07.Compact

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
namespace Unified.Theory07
variable {ℓ s M : ℝ} {u : ℕ → ℝ → ℝ}

theorem residual_limit (hl : 0 < ℓ) (hs : 0 < s) (hp : 0 < M)
    (hub : ∀ k, Density k → energy ℓ s k ≤ M) (hu : ∀ n, Density (u n))
    (he : Tendsto (fun n => energy ℓ s (u n)) atTop (𝓝 M)) :
    Tendsto (fun n => ∫ x, (profile ℓ s M (u n) x - u n x)^2) atTop (𝓝 0) := by
  let C := (2/ℓ)/s
  let B := M*C^2+C
  have hc : 0 < C := by unfold C; positivity
  have hb : 0 < B := by unfold B; positivity
  apply tendsto_order.2
  constructor
  · intro r hr
    exact Eventually.of_forall fun n => hr.trans_le (integral_nonneg fun x => sq_nonneg _)
  intro ε hε
  let t := s*ε/B
  have ht : 0 < t := by unfold t; positivity
  have htb : t*B = s*ε := div_mul_cancel₀ _ hb.ne'
  have hsmall : ∀ᶠ n in atTop, M - energy ℓ s (u n) < t*s*ε/(1+2*t) := by
    have hd := tendsto_const_nhds (x := M) |>.sub he
    rw [sub_self] at hd
    exact hd.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hsmall] with n hn
  let g := profile ℓ s M (u n)
  obtain ⟨hg,hG⟩ := profile_trial hl hs hp (hu n)
  have hG' : (∫ x, g x) ≤ C := hG
  have hq := quadratic_test hl hs hub (hu n) hg ht
  have hgap := gap_bound hl hs (hu n) hg (M := M) rfl
  have hb' : M*(∫ x, g x)^2 + (∫ x, g x) ≤ B :=
    add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (integral_nonneg hg.nonneg) hG' 2) hp.le) hG'
  have hn' := (lt_div_iff₀ (by positivity : 0 < 1+2*t)).mp hn
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*t*s by positivity)
  change 2*t*s*(∫ x, (g x - u n x)^2) < 2*t*s*ε
  linarith only [hn',hq, mul_le_mul_of_nonneg_left hgap ht.le,
    mul_le_mul_of_nonneg_left hb' (sq_nonneg t), congrArg (fun z => t*z) htb]

/-- A bounded integrable weight detects no difference in the limit. -/
theorem weighted_gap (hs : 0 < s) (hu : ∀ n, Density (u n))
    {v : ℕ → ℝ → ℝ} (hv : ∀ n, Trial s (v n))
    (hd : Tendsto (fun n => ∫ x, (v n x-u n x)^2) atTop (𝓝 0))
    {w : ℝ → ℝ} (wi : Integrable w) (wn : ∀ x, 0 ≤ w x) (wb : ∀ x, w x ≤ 1) :
    Tendsto (fun n => (∫ x, w x * v n x) - ∫ x, w x * u n x) atTop (𝓝 0) := by
  have hw : ∀ᵐ x ∂volume, ‖w x‖ ≤ 1 :=
    Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (wn x)]; exact wb x
  let W := ∫ x, w x
  have hW : 0 ≤ W := integral_nonneg wn
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let t := ε/(W+1)
  have ht : 0 < t := by unfold t; positivity
  have he : t*(W+1) = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hd.eventually (gt_mem_nhds (show 0 < t^2 by positivity))] with n hn
  have hv' := (hv n).integrable.bdd_mul wi.aestronglyMeasurable hw
  have hu' := (hu n).integrable.bdd_mul wi.aestronglyMeasurable hw
  have hg := square_gap_integrable hs (hu n) (hv n)
  have hi := hv'.sub hu'
  let d := fun x => w x * v n x - w x * u n x
  have hp : (∫ x, 2*t*|d x|) ≤ ∫ x, (v n x-u n x)^2 + t^2*w x := by
    apply integral_mono (hi.abs.const_mul _) (hg.add (wi.const_mul _))
    intro x
    change 2*t*|w x * v n x - w x * u n x| ≤ (v n x-u n x)^2 + t^2*w x
    rw [← mul_sub,abs_mul,abs_of_nonneg (wn x)]
    nlinarith [sq_nonneg (|v n x-u n x| - t*w x),
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (wn x) (wb x)) (sq_nonneg t),
      sq_abs (v n x-u n x)]
  rw [integral_const_mul,integral_add hg (wi.const_mul _),integral_const_mul] at hp
  rw [Real.dist_eq,sub_zero,← integral_sub hv' hu']
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*t by positivity)
  have ha : |∫ x, d x| ≤ ∫ x, |d x| := abs_integral_le_integral_abs
  change 2*t*|∫ x, d x| < 2*t*ε
  change (∫ x, (v n x-u n x)^2) < t^2 at hn
  change 2*t*(∫ x, |d x|) ≤ (∫ x, (v n x-u n x)^2) + t^2*W at hp
  linarith only [hn,hp,mul_le_mul_of_nonneg_left ha ht.le,congrArg (fun z => t*z) he,
    mul_pos ht hε]

#print axioms residual_limit
#print axioms weighted_gap
#check weighted_gap
end Unified.Theory07
