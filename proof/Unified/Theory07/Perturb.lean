import Unified.Theory07.Powers

open Real MeasureTheory Filter
noncomputable section
namespace Unified.Theory07
variable {n z : ℝ → ℝ} {β p q τ a φ u b ℓ η y : ℝ}

theorem perturb_signed (hl : 0 < ℓ) (hz : Moments n z) (ht : 0 < τ) (η : ℝ) :
    let v := fun x => truncation n z τ x - η*n x
    0 ≤ interaction ℓ v v :=
  signed_nonnegative hl ((truncation_integrable hz ht).1.sub (hz.prob.integrable.const_mul η))

/-- The sharp estimate applies also at zero mass, without normalizing the truncation. -/
theorem truncation_energy (hb : 0 < b) (hl : 0 < ℓ) (hz : Moments n z)
    (ht : 0 < τ) (hy : τ*u < 1) :
    interaction ℓ (truncation n z τ) (truncation n z τ) ≤
      2/(ℓ*(1+b^2)) * diag (truncation n z τ) +
      sharp b ℓ * massCap τ u (avg n z) (second n z) := by
  obtain ⟨hi,h₂⟩ := truncation_integrable hz ht
  have H := cert_energy_unconditional hb hl ((truncation_bounds hz ht).mono fun _ hx => hx.1) hi h₂
  rw [← potential_eq_convolution] at H
  exact H.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (truncation_mass hz ht hy) (sharp_pos hb hl).le))

/-- cert-perturb with the original Gaussian tilt and arbitrary positive scales. -/
theorem cert_perturb (hb : 0 < b) (hl : 0 < ℓ) (hf : 0 < φ) (hn : Density n)
    (hq : 0 ≤ q) (hqb : q ≤ β) (hbp : β ≤ p) (hp : p ≤ 1/2)
    (ht : 0 < τ) (hu : 0 < u) (hy : τ*u < 1) (hs : linSlope p (τ*u) ≤ 1)
    (he : 0 ≤ η) (ha : 0 ≤ a) :
    let z := zeta φ β n
    let s := 2/(ℓ*(1+b^2))
    (2*η-η^2)*interaction ℓ n n - 2*η*τ*coupling ℓ n z ≤
      sharp b ℓ * massCap τ u (avg n z) (second n z) + s*diag n -
      s*φ*(a*(linSlope p (τ*u)*avg n z - linOffset p (τ*u) u) - avg n gauss*Lzero a q p) := by
  intro z s
  have hz := zeta_moments hf hn (hq.trans hqb) (hbp.trans hp)
  have H := (perturb_lower hl hz ht he).trans (truncation_energy hb hl hz ht hy)
  have h₁ := avg_support hz (hq.trans hqb) hbp ht hu hy hs
  have h₂ := cert_powers_loss hf hn ht ha hq hqb hbp hp
  have h₃ := (mul_le_mul_of_nonneg_left (sub_le_sub
    (mul_le_mul_of_nonneg_left h₁ ha) (le_refl (avg n gauss * Lzero a q p))) hf.le).trans h₂
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ s by unfold s; positivity)
  unfold z s at *
  linarith only [H,h₄]

theorem sharp_test_coeff (hb : 0 < b) (hl : 0 < ℓ) :
    sharp b ℓ = (b^2/(1+b^2))/(1+(π-arctan b)/b) := by
  have hr : ℓ*radius b ℓ = (π-arctan b)/b := by unfold radius; field_simp
  rw [sharp,hr,div_div]

/-- The adjacent unperturbed energy test at the same kernel scale. -/
theorem cert_energy_test (hb : 0 < b) (hn : Density n) :
    let ℓ : ℝ := 119/100
    let s := (2/ℓ)/(1+b^2)
    let M := (b^2/(1+b^2))/(1+(π-arctan b)/b)
    interaction ℓ n n - s*diag n - M ≤ 0 := by
  intro ℓ s M
  have hl : 0 < ℓ := by unfold ℓ; norm_num
  have hn₂ := (memLp_two_iff_integrable_sq hn.integrable.aestronglyMeasurable).mpr
    (by simpa only [pow_two] using hn.square)
  have H := cert_energy_unconditional hb hl hn.nonneg hn.integrable hn₂
  rw [← potential_eq_convolution,hn.mass,one_pow,mul_one] at H
  change interaction ℓ n n ≤ 2/(ℓ*(1+b^2))*diag n + sharp b ℓ at H
  have hM : sharp b ℓ = M := sharp_test_coeff hb hl
  have hS : 2/(ℓ*(1+b^2)) = s := by unfold s; rw [div_div]
  rw [hM,hS] at H
  linarith only [H]

/-- The support-test row of cert-tests, including its sign and actual coefficients. -/
theorem cert_support_test (hb : 0 < b) (hn : Density n)
    (hq : 0 ≤ q) (hqb : q ≤ β) (hbp : β ≤ p) (hp : p ≤ 1/2)
    (hy : 0 < y) (hy' : y < 1) (hu : 0 < u) (ha : 0 < a) (hs : linSlope p y ≤ 1) :
    let ℓ : ℝ := 119/100
    let z := zeta phiZero β n
    let s := (2/ℓ)/(1+b^2)
    let M := (b^2/(1+b^2))/(1+(π-arctan b)/b)
    let η := 1-y
    let τ := y/u
    let r := avg n z
    (2*η-η^2)*interaction ℓ n n - 2*η*τ*coupling ℓ n z -
      M*(1-2*τ*r+τ^2*r^2+τ^2*(second n z-2*u*r+u^2)/(2*η)) - s*diag n +
      s*phiZero*(a*(linSlope p y*r-linOffset p y u)-Lzero a q p*avg n gauss) ≤ 0 := by
  intro ℓ z s M η τ r
  have hl : 0 < ℓ := by unfold ℓ; norm_num
  have ht : 0 < τ := div_pos hy hu
  have htu : τ*u = y := div_mul_cancel₀ y hu.ne'
  have H := cert_perturb hb hl phiZero_pos hn hq hqb hbp hp ht hu
    (htu.trans_lt hy') (by rw [htu]; exact hs) (sub_nonneg.mpr hy'.le) ha.le
  change (2*η-η^2)*interaction ℓ n n - 2*η*τ*coupling ℓ n z ≤
    sharp b ℓ * massCap τ u r (second n z) + 2/(ℓ*(1+b^2))*diag n -
    2/(ℓ*(1+b^2))*phiZero*(a*(linSlope p (τ*u)*r - linOffset p (τ*u) u) -
      avg n gauss*Lzero a q p) at H
  have hM : sharp b ℓ = M := sharp_test_coeff hb hl
  have hS : 2/(ℓ*(1+b^2)) = s := by unfold s; rw [div_div]
  rw [hM,hS,massCap,htu,← show η = 1-y from rfl] at H
  linarith only [H]

#print axioms perturb_signed
#print axioms truncation_energy
#print axioms cert_perturb
#print axioms sharp_test_coeff
#print axioms cert_energy_test
#print axioms cert_support_test
#check cert_support_test
end Unified.Theory07
