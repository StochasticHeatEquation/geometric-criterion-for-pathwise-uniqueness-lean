import Pot2
open MeasureTheory Real Set Filter Topology
noncomputable section
namespace CertAnalytic
set_option maxHeartbeats 900000
variable {l : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]

theorem pot_pair (hl : 0 < l) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {h : ℝ → ℝ} (hh : HOne h) :
    pair l h (pot l μ) = ∫ x, h x ∂μ := by
  let F := fun x t => deriv h x * dk l x t + l^2 * (h x*K l t x)
  have hK : MemLp (fun p : ℝ × ℝ => K l p.2 p.1) 2 (volume.prod μ) :=
    (memLp_two_iff_integrable_sq (by unfold K; fun_prop)).mpr (prod_sq hl μ)
  have hdk : Measurable (fun p : ℝ × ℝ => dk l p.1 p.2) := by
    unfold dk K
    exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop) (by fun_prop)
  have hD := (memLp_two_iff_integrable_sq (μ := volume.prod μ)
    hdk.aestronglyMeasurable).mpr (dk_prod hl μ)
  have hi : Integrable (Function.uncurry F) (volume.prod μ) :=
    ((hh.slope.comp_fst μ).integrable_mul hD).add
      (((hh.val.comp_fst μ).integrable_mul hK).const_mul (l^2))
  have e (t : ℝ) : (∫ x, F x t) = h t * (2*l) := by
    have rep := (div_eq_iff (show 2*l ≠ 0 by positivity)).mp (reproduce hl t hh)
    apply Eq.trans _ rep
    apply integral_congr_ae
    filter_upwards [volume.ae_ne t] with x hx
    unfold F
    rw [dk_eq hx]
  have d (x : ℝ) : deriv h x * deriv (pot l μ) x + l^2*(h x*pot l μ x) = ∫ t, F x t ∂μ := by
    have hd := pot_diff hl μ x
    unfold F
    rw [integral_add (hd.1.const_mul (deriv h x)) (((K_int hl μ x).const_mul (h x)).const_mul (l^2)),
      integral_const_mul,integral_const_mul,integral_const_mul,hd.2.deriv]
    rfl
  unfold pair
  simp_rw [d]
  rw [integral_integral_swap hi]
  simp_rw [e]
  rw [integral_mul_const,mul_div_cancel_right₀ _ (by positivity)]

theorem pot_norm (hl : 0 < l) (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    pair l (pot l μ) (pot l μ) = Unified.Theory02.energy l μ := by
  rw [pot_pair hl μ (pot_HOne hl μ)]
  rfl

#print axioms pot_HOne
#print axioms pot_pair
#print axioms pot_norm
end CertAnalytic
