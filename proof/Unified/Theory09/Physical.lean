import Unified.Theory09.Gaussian
import Unified.Theory09.Endpoint

open MeasureTheory Real Set Filter Topology
noncomputable section
namespace Unified.Theory09

/-- At fixed physical heat lag t and location y take a = √(c/t).
The weight is exactly p_t(y-·). The global t^(-k) factors can be
kept outside the pairing. -/
theorem physical_tensors {t l : ℝ} (ht : 0 < t) (y a : ℝ) (hl : 0 ≤ l)
    {φ : ℝ → ℝ} (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hn : ∀ r, 0 ≤ φ r) (hi : (∫ r, φ r) = 1) :
    let w := MildKernel.φ t y 0
    let f := fun r => smoothCusp l φ (a*r)
    ∃ F : ℕ → ℝ → ℝ → ℝ, (∀ n, SmoothSum (F n)) ∧ (∀ n x z, |F n x z| ≤ 1) ∧
      (∀ x z, Tendsto (fun n => F n x z) atTop (𝓝 (f (x-z)))) ∧
      ∀ s : ℝ, s = 1 ∨ s = -1 →
        TendstoUniformly (fun n (q : ℝ × ℝ) =>
          deriv (deriv (fun x => w x * w q.2 *
            (if s = 1 then F n x q.2 else F n q.2 x))) q.1)
          (fun q => d2 w (fun _ => 1) f s 1 q.1 q.2) atTop := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hc
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hd (x : ℝ) : HasDerivAt (fun r => a*r) a x := by simpa using (hasDerivAt_id' x).const_mul a
  let g := fun r => slope l φ (a*r)*a
  let h := fun r => (l^2*smoothCusp l φ (a*r) - 2*l*φ (a*r))*a*a
  have hcont : Continuous (smoothCusp l φ) := continuous_iff_continuousAt.mpr fun x =>
    (cusp_deriv l hc hk x).continuousAt
  refine gaussian_tensors ht y (g := g) (h := h)
    (fun x => (cusp_deriv l hc hk _).comp x (hd x))
    (fun x => ((cusp_second l hc hk _).comp x (hd x)).mul_const a)
    (by unfold h; fun_prop) (fun x => cusp_unit l hc hk hl hn hi _)
    (B := max (l*|a|) ((l^2 + 2*l*B)*|a| * |a|)) ?_ ?_
  · intro x
    unfold g
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (slope_bound hc hk hn hi hl _) (abs_nonneg _)).trans
      (le_max_left _ _)
  · intro x
    unfold h
    rw [abs_mul,abs_mul]
    refine le_trans ?_ (le_max_right _ _)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
      (add_le_add ?_ ?_)) (abs_nonneg _)) (abs_nonneg _)
    · rw [abs_mul,abs_of_nonneg (sq_nonneg l)]
      exact mul_le_of_le_one_right (sq_nonneg _) (cusp_unit l hc hk hl hn hi _)
    · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*l)]
      exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).ge.trans (hB _)) (by positivity)

/-- Stop-space integration of a uniformly approximated heat variation.
The section law λ is the actual, not necessarily normalized state.
The bound on its mass is used only almost everywhere before the stop. -/
theorem stopped_heat_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (state : Ω → Measure ℝ) [∀ ω, IsFiniteMeasure (state ω)]
    {M : ℝ} (hstate : ∀ᵐ ω ∂μ, (state ω).real univ ≤ M)
    {F : ℕ → ℝ × ℝ → ℝ} {G : ℝ × ℝ → ℝ} (ht : TendstoUniformly F G atTop)
    (hf : ∀ n, ∀ᵐ ω ∂μ, Integrable (F n) ((state ω).prod (state ω)))
    (hg : ∀ᵐ ω ∂μ, Integrable G ((state ω).prod (state ω)))
    (hF : ∀ n, Integrable (fun ω => ∫ p, F n p ∂(state ω).prod (state ω)) μ)
    (hG : Integrable (fun ω => ∫ p, G p ∂(state ω).prod (state ω)) μ) :
    Tendsto (fun n => ∫ ω, ∫ p, F n p ∂(state ω).prod (state ω) ∂μ) atTop
      (𝓝 (∫ ω, ∫ p, G p ∂(state ω).prod (state ω) ∂μ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let C := M^2 * μ.real univ
  have hC : 0 ≤ C := by unfold C; positivity
  let d := ε/(C+1)
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [Metric.tendstoUniformly_iff.mp ht d hd] with n hn
  rw [dist_eq_norm,← integral_sub (hF n) hG]
  refine (norm_integral_le_of_norm_le_const (C := d*M^2) ?_).trans_lt ?_
  · filter_upwards [hstate,hf n,hg] with ω hw hf' hg'
    rw [← integral_sub hf' hg']
    refine (norm_integral_le_of_norm_le_const (C := d) ?_).trans ?_
    · filter_upwards with p
      simpa only [dist_comm (G p),dist_eq_norm] using (hn p).le
    · have hu : ((state ω).prod (state ω)).real univ = (state ω).real univ ^ 2 := by
        simpa only [univ_prod_univ,sq] using
          (measureReal_prod_prod (μ := state ω) (ν := state ω) univ univ)
      rw [hu]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 2) hd.le
  · rw [mul_assoc]
    change d*C < ε
    calc
      d*C < d*(C+1) := mul_lt_mul_of_pos_left (by linarith) hd
      _ = ε := div_mul_cancel₀ _ (by positivity)

#print axioms physical_tensors
#print axioms stopped_heat_limit
end Unified.Theory09
