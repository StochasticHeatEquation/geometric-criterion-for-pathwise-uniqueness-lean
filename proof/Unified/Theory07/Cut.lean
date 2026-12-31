import Unified.Theory07.Signed

open MeasureTheory Set Filter Real
noncomputable section
namespace Unified.Theory07
variable {n z : ℝ → ℝ} {ℓ τ u η : ℝ}

def cut (τ z : ℝ) := max (1-τ*z) 0
def truncation (n z : ℝ → ℝ) (τ x : ℝ) := n x * cut τ (z x)
def avg (n z : ℝ → ℝ) := ∫ x, n x * z x
def second (n z : ℝ → ℝ) := ∫ x, n x * z x ^ 2
def coupling (ℓ : ℝ) (n z : ℝ → ℝ) := ∫ x, (n x * z x) * potential ℓ n x
def massCap (τ u r B : ℝ) :=
  (1-τ*r)^2 + τ^2*(B-2*u*r+u^2)/(2*(1-τ*u))

structure Moments (n z : ℝ → ℝ) : Prop where
  prob : Density n
  meas : AEStronglyMeasurable z volume
  pos : ∀ᵐ x ∂volume, 0 ≤ z x
  first : Integrable (fun x => n x * z x)
  square : Integrable (fun x => n x * z x ^ 2)

theorem cut_range (ht : 0 < τ) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ cut τ a ∧ cut τ a ≤ 1 :=
  ⟨le_max_right _ _,max_le (sub_le_self _ (mul_nonneg ht.le ha)) zero_le_one⟩

theorem cut_envelope (hy : τ*u < 1) (a : ℝ) :
    cut τ a ≤ 1-τ*a + τ^2/(4*(1-τ*u))*(a^2-2*u*a+u^2) := by
  have hd : 0 < 4*(1-τ*u) := by linarith
  rw [div_mul_eq_mul_div]
  apply max_le
  · apply le_add_of_nonneg_right
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (a-u)])) hd.le
  · rw [← sub_le_iff_le_add',le_div_iff₀ hd]
    nlinarith only [sq_nonneg (τ*(a-u)-2*(1-τ*u))]

theorem truncation_bounds (hz : Moments n z) (ht : 0 < τ) :
    ∀ᵐ x ∂volume, 0 ≤ truncation n z τ x ∧ truncation n z τ x ≤ n x := by
  filter_upwards [hz.prob.nonneg,hz.pos] with x hx ha
  exact ⟨mul_nonneg hx (cut_range ht ha).1,mul_le_of_le_one_right hx (cut_range ht ha).2⟩

theorem truncation_integrable (hz : Moments n z) (ht : 0 < τ) :
    Integrable (truncation n z τ) ∧ MemLp (truncation n z τ) 2 volume := by
  have hm : AEStronglyMeasurable (truncation n z τ) volume :=
    hz.prob.integrable.aestronglyMeasurable.mul
      ((aestronglyMeasurable_const.sub (hz.meas.const_mul τ)).sup aestronglyMeasurable_const)
  constructor
  · refine hz.prob.integrable.mono' hm ?_
    filter_upwards [truncation_bounds hz ht] with x hx
    rw [norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  · apply (memLp_two_iff_integrable_sq hm).mpr
    refine hz.prob.square.mono' (by simp only [pow_two]; exact hm.mul hm) ?_
    filter_upwards [truncation_bounds hz ht] with x hx
    rw [norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [hx.1,hx.2]

theorem perturb_lower (hl : 0 < ℓ) (hz : Moments n z) (ht : 0 < τ) (he : 0 ≤ η) :
    2*η*(interaction ℓ n n - τ*coupling ℓ n z) - η^2*interaction ℓ n n ≤
      interaction ℓ (truncation n z τ) (truncation n z τ) := by
  have hh := (truncation_integrable hz ht).1
  have h := hz.prob
  have hf := potential_meas ℓ h
  have hb : ∀ᵐ x ∂volume, ‖potential ℓ n x‖ ≤ 1 := Eventually.of_forall (potential_norm hl h)
  refine le_trans ?_ (interaction_lower hl hh h.integrable η)
  refine sub_le_sub ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold interaction coupling
  rw [← integral_const_mul, ← integral_sub (h.integrable.mul_bdd hf hb)
    ((hz.first.mul_bdd hf hb).const_mul τ)]
  apply integral_mono_ae ((h.integrable.mul_bdd hf hb).sub ((hz.first.mul_bdd hf hb).const_mul τ))
    (hh.mul_bdd hf hb)
  filter_upwards [h.nonneg] with x hx
  have hu : 1-τ*z x ≤ cut τ (z x) := le_max_left _ _
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hx)
    (potential_bounds hl h x).1
  change n x * potential ℓ n x - τ * (n x * z x * potential ℓ n x) ≤
    n x * cut τ (z x) * potential ℓ n x
  linarith

theorem truncation_mass (hz : Moments n z) (ht : 0 < τ) (hy : τ*u < 1) :
    (∫ x, truncation n z τ x)^2 ≤ massCap τ u (avg n z) (second n z) := by
  let c := τ^2/(4*(1-τ*u))
  let d := fun x => n x - τ*(n x*z x)
  let p := fun x => n x*z x^2 - (2*u)*(n x*z x) + u^2*n x
  have hd : Integrable d := hz.prob.integrable.sub (hz.first.const_mul τ)
  have hp : Integrable p := (hz.square.sub (hz.first.const_mul (2*u))).add
    (hz.prob.integrable.const_mul (u^2))
  have idd : (∫ x, d x) = 1-τ*avg n z := by
    unfold d avg
    rw [integral_sub hz.prob.integrable (hz.first.const_mul _),integral_const_mul,hz.prob.mass]
  have ipp : (∫ x, p x) = second n z - 2*u*avg n z + u^2 := by
    have hh := integral_add' (hz.square.sub (hz.first.const_mul (2*u)))
      (hz.prob.integrable.const_mul (u^2))
    rw [integral_sub' hz.square (hz.first.const_mul (2*u)),
      integral_const_mul,integral_const_mul,hz.prob.mass,mul_one] at hh
    exact hh
  have hi := (truncation_integrable hz ht).1
  have hm : (∫ x, truncation n z τ x) ≤ 1 :=
    (integral_mono_ae hi hz.prob.integrable ((truncation_bounds hz ht).mono
      fun _ hx => hx.2)).trans hz.prob.mass.le
  have hlo : 1-τ*avg n z ≤ ∫ x, truncation n z τ x := by
    rw [← idd]
    apply integral_mono_ae hd hi
    filter_upwards [hz.prob.nonneg] with x hx
    change n x - τ*(n x*z x) ≤ n x * cut τ (z x)
    linarith [mul_le_mul_of_nonneg_left (show 1-τ*z x ≤ cut τ (z x) from le_max_left _ _) hx]
  have hhi : (∫ x, truncation n z τ x) ≤ ∫ x, d x + c*p x := by
    apply integral_mono_ae hi (hd.add (hp.const_mul c))
    filter_upwards [hz.prob.nonneg] with x hx
    change n x * cut τ (z x) ≤ d x + c * p x
    unfold d p c
    linarith [mul_le_mul_of_nonneg_left (cut_envelope hy (z x)) hx]
  have hh := integral_add' hd (hp.const_mul c)
  rw [integral_const_mul,idd,ipp] at hh
  have hupper := hhi.trans_eq hh
  have fact : ∀ a b : ℝ, a ≤ 1 → b ≤ a → a^2 ≤ b^2 + 2*(a-b) := by
    intro a b ha hb
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 2-a-b by linarith)]
  refine (fact _ _ hm hlo).trans ?_
  unfold massCap
  have eq : τ^2*(second n z - 2*u*avg n z + u^2)/(2*(1-τ*u)) =
      2*(c*(second n z - 2*u*avg n z + u^2)) := by
    unfold c
    have hh' := sub_pos.mpr hy
    field_simp
    ring
  rw [eq]
  linarith only [hupper]

#print axioms cut_range
#print axioms cut_envelope
#print axioms truncation_bounds
#print axioms truncation_integrable
#print axioms perturb_lower
#print axioms truncation_mass
#check truncation_mass
end Unified.Theory07
