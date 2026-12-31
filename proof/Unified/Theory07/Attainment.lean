import Unified.Theory07.Limit

open MeasureTheory Set Filter Real
open scoped Convolution
noncomputable section
namespace Unified.Theory07
variable {ℓ s M b : ℝ} {g h : ℝ → ℝ}

/-- On the positive set the field equals M. Normalization therefore divides
the energy per mass by the surviving mass once more. -/
theorem normalized_value (hl : 0 < ℓ) (hs : 0 < s)
    (he : g = profile ℓ s M g)
    (hd : Density (fun x => (∫ y, g y)⁻¹ * g x)) :
    energy ℓ s (fun x => (∫ y, g y)⁻¹ * g x) = M / (∫ y, g y) := by
  let m := ∫ y, g y
  let k := fun x => m⁻¹ * g x
  have heq (x : ℝ) : fieldValue ℓ s k x * k x = (M/m) * k x := by
    by_cases hx : g x = 0
    · simp [k,hx]
    have hi : M < potential ℓ g x := by
      by_contra ht
      have ha := congrFun he x
      rw [profile,max_eq_right (sub_nonpos.mpr (le_of_not_gt ht)),zero_div] at ha
      exact hx ha
    have ha := congrFun he x
    rw [profile,max_eq_left (sub_nonneg.mpr hi.le)] at ha
    have hsx : s * g x = potential ℓ g x - M := by rw [ha,mul_div_cancel₀ _ hs.ne']
    suffices fieldValue ℓ s k x = M/m by rw [this]
    unfold fieldValue k
    rw [potential_scale, mul_left_comm s, ← mul_sub, hsx, sub_sub_cancel, div_eq_inv_mul]
  change energy ℓ s k = M/m
  rw [← pair_self hl s hd]
  change (∫ x, fieldValue ℓ s k x * k x) = M/m
  simp_rw [heq,integral_const_mul]
  have hk : (∫ x, k x) = 1 := hd.mass
  rw [hk,mul_one]

theorem no_mass_loss (hl : 0 < ℓ) (hs : 0 < s) (hp : 0 < M)
    (hub : ∀ k, Density k → energy ℓ s k ≤ M)
    (hg : Trial s g) (hm : 0 < ∫ x, g x) (hm' : (∫ x, g x) ≤ 1)
    (he : g = profile ℓ s M g) : Density g ∧ energy ℓ s g = M := by
  have hd := normalize_density (Eventually.of_forall hg.nonneg) hg.integrable
    ((memLp_two_iff_integrable_sq hg.integrable.aestronglyMeasurable).mpr
      (by simpa only [pow_two] using hg.square hs)) hm
  have hv := normalized_value hl hs he hd
  have hge := (div_le_iff₀ hm).mp (hv.ge.trans (hub _ hd))
  have h1 : (∫ x, g x) = 1 :=
    le_antisymm hm' (le_of_mul_le_mul_left (by rwa [mul_one]) hp)
  refine ⟨⟨Eventually.of_forall hg.nonneg,hg.integrable,h1,hg.square hs⟩,?_⟩
  simpa only [h1,inv_one,one_mul,div_one] using hv

/-- The positive supremum is attained on the full line. -/
theorem cert_attainment (hl : 0 < ℓ) (hs : 0 < s) (hu : s < 2/ℓ) :
    ∃ h, Density h ∧ 0 < energy ℓ s h ∧ ∀ k, Density k → energy ℓ s k ≤ energy ℓ s h := by
  obtain ⟨M,g,hp,hub,hg,hm,hm',he⟩ := subprobability_limit hl hs hu
  obtain ⟨hd,hval⟩ := no_mass_loss hl hs hp hub hg hm hm' he
  exact ⟨g,hd,hval.symm ▸ hp,fun k hk => (hub k hk).trans hval.ge⟩

theorem sharp_attained (hb : 0 < b) (hl : 0 < ℓ) :
    ∃ h, Density h ∧ energy ℓ (2/(ℓ*(1+b^2))) h = sharp b ℓ ∧
      ∀ k, Density k → energy ℓ (2/(ℓ*(1+b^2))) k ≤ sharp b ℓ := by
  obtain ⟨hs,hu⟩ := parameter_range hb hl
  obtain ⟨h,hd,hp,hm⟩ := cert_attainment hl hs hu
  have he := maximizer_value hb hl rfl hd hp hm
  exact ⟨h,hd,he,fun k hk => (hm k hk).trans he.le⟩

/-- Supremum statement with the original L² domain spelled out. -/
theorem positive_supremum (hl : 0 < ℓ) (hs : 0 < s) (hu : s < 2/ℓ) :
    let S := {z : ℝ | ∃ h : ℝ → ℝ, (∀ᵐ x ∂volume, 0 ≤ h x) ∧ (∫ x, h x) = 1 ∧
      MemLp h 2 volume ∧ energy ℓ s h = z}
    0 < sSup S ∧ IsGreatest S (sSup S) := by
  intro S
  obtain ⟨h,hd,hp,hm⟩ := cert_attainment hl hs hu
  have hg : IsGreatest S (energy ℓ s h) := by
    refine ⟨⟨h,hd.nonneg,hd.mass,?_,rfl⟩,?_⟩
    · apply (memLp_two_iff_integrable_sq hd.integrable.aestronglyMeasurable).mpr
      simpa only [pow_two] using hd.square
    · rintro _ ⟨k,hn,h1,h2,rfl⟩
      have hi : Integrable k := by
        by_contra hi
        rw [integral_undef hi] at h1
        exact zero_ne_one h1
      exact hm k ⟨hn,hi,h1,by
        simpa only [pow_two] using (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp h2⟩
  rw [hg.csSup_eq]
  exact ⟨hp,hg⟩

/-- The sharp energy inequality with no attainment or regularity hypothesis. -/
theorem cert_energy_unconditional (hb : 0 < b) (hl : 0 < ℓ)
    (hn : ∀ᵐ x ∂volume, 0 ≤ h x) (hi : Integrable h) (h₂ : MemLp h 2 volume) :
    (∫ x, h x * (expKernel ℓ ⋆ h) x) ≤
      (2/(ℓ*(1+b^2))) * (∫ x, h x^2) +
      b^2 / ((1+b^2)*(1+ℓ*((π-arctan b)/(b*ℓ)))) * (∫ x, h x)^2 := by
  apply cert_energy_of_attainment hb hl _ hn hi h₂
  intro s hs hu
  obtain ⟨k,hk,_,hm⟩ := cert_attainment hl hs hu
  exact ⟨k,hk,hm⟩

#check cert_attainment
#check sharp_attained

#print axioms normalized_value
#print axioms no_mass_loss
#print axioms cert_attainment
#print axioms sharp_attained
#print axioms positive_supremum
#print axioms cert_energy_unconditional
#check cert_energy_unconditional
end Unified.Theory07
