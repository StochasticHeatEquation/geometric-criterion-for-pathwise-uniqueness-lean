import Unified.Theory07.Arc

open MeasureTheory Set Filter Real
noncomputable section
namespace Unified.Theory07
variable {b ℓ s m : ℝ} {h : ℝ → ℝ}

def sharp (b ℓ : ℝ) := b^2 / ((1+b^2)*(1+ℓ*radius b ℓ))

theorem sharp_pos (hb : 0 < b) (hl : 0 < ℓ) : 0 < sharp b ℓ := by
  have := radius_pos hb hl
  unfold sharp
  positivity

/-- Actual matching from extremality. The contact point and both endpoint slopes
are conclusions. The full mass lies between the two contacts. -/
theorem maximizer_arc (hb : 0 < b) (hl : 0 < ℓ) (hs : s = 2/(ℓ*(1+b^2)))
    (hh : Density h) (he : energy ℓ s h = m) (hp : 0 < m)
    (hm : ∀ k, Density k → energy ℓ s k ≤ energy ℓ s h) :
    ∃ c, EqOn (fun x => (potential ℓ h x, slope ℓ h x))
      (fun x => (arc b ℓ m c x, speed b ℓ m c x))
      (Icc (c-radius b ℓ) (c+radius b ℓ)) ∧
      slope ℓ h (c-radius b ℓ) = ℓ*m ∧ slope ℓ h (c+radius b ℓ) = -ℓ*m ∧
      (∫ x in (c-radius b ℓ)..(c+radius b ℓ), h x) = 1 := by
  have hs' : 0 < s := by rw [hs]; positivity
  have hprof : h =ᵐ[volume] profile ℓ s m h := by
    rw [← he]
    exact energy_maximizer_equation hl hs' hh hm
  obtain ⟨a,ha,hv,_,hz⟩ := initial_contact hl hh hp hprof
  let c := a + radius b ℓ
  have hc : c - radius b ℓ = a := add_sub_cancel_right _ _
  have hab : c - radius b ℓ ≤ c + radius b ℓ := by linarith [radius_pos hb hl]
  have hd := maximizer_ode hl hs' hh hm
  rw [he] at hd
  have eq := match_arc hb hl hp hs hd (c := c) (by rw [hc,ha]) (by rw [hc,hv])
  have hr := eq (right_mem_Icc.mpr hab)
  obtain ⟨_,_,h₁,h₂⟩ := arc_ends hb hl m c
  have hR : potential ℓ h (c+radius b ℓ) = m := (congrArg Prod.fst hr).trans h₁
  have hD : slope ℓ h (c+radius b ℓ) = -ℓ*m := (congrArg Prod.snd hr).trans h₂
  exact ⟨c,eq,by rw [hc,hv],hD,mass_between hl hh hab (by rw [hc]; exact hz) (by rw [hR,hD])⟩

/-- Integrate the acceleration on the arc, using the total mass in place of
a separate trigonometric integral. -/
theorem maximizer_balance (hb : 0 < b) (hl : 0 < ℓ) (hs : s = 2/(ℓ*(1+b^2)))
    (hh : Density h) (he : energy ℓ s h = m) (hp : 0 < m)
    (hm : ∀ k, Density k → energy ℓ s k ≤ energy ℓ s h) :
    2*ℓ*m + 2*radius b ℓ*ℓ^2*m = (b*ℓ)^2*s := by
  obtain ⟨c,eq,hL,hR,hmass⟩ := maximizer_arc hb hl hs hh he hp hm
  let a := c-radius b ℓ
  let d := c+radius b ℓ
  have had : a ≤ d := by unfold a d; linarith [radius_pos hb hl]
  have hs' : 0 < s := by rw [hs]; positivity
  let g := profile ℓ s m h
  have hg : Continuous g := profile_continuous hl hh s m
  have hgm : (∫ x in a..d, g x) = 1 := by
    have hprof : h =ᵐ[volume] g := by
      unfold g
      rw [← he]
      exact energy_maximizer_equation hl hs' hh hm
    exact (intervalIntegral.integral_congr_ae (a := a) (b := d) (f := g) (g := h)
      (hprof.symm.mono fun _ hx _ => hx)).trans hmass
  have hder (x : ℝ) (hx : x ∈ uIcc a d) :
      HasDerivAt (slope ℓ h) (ℓ^2*m - ((b*ℓ)^2*s)*g x) x := by
    rw [uIcc_of_le had] at hx
    have hx' : potential ℓ h x = arc b ℓ m c x := congrArg Prod.fst (eq hx)
    have hle : m ≤ potential ℓ h x := hx'.symm ▸ arc_above hb hl hp hx
    have ho := above_contact_oscillator hb hl hs hh hm (x := x) (by rw [he]; exact hle)
    rw [he] at ho
    convert ho using 1
    unfold g profile
    rw [max_eq_left (sub_nonneg.mpr hle)]
    field_simp
    ring
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun x => ℓ^2*m - ((b*ℓ)^2*s)*g x) hder
    ((continuous_const.sub (continuous_const.mul hg)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (f := fun _ => ℓ^2*m) (g := fun x => ((b*ℓ)^2*s)*g x) intervalIntegrable_const
      ((continuous_const.mul hg).intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, hgm] at hI
  unfold a d at hI
  rw [hL,hR] at hI
  linarith

theorem maximizer_value (hb : 0 < b) (hl : 0 < ℓ) (hs : s = 2/(ℓ*(1+b^2)))
    (hh : Density h) (hp : 0 < energy ℓ s h)
    (hm : ∀ k, Density k → energy ℓ s k ≤ energy ℓ s h) :
    energy ℓ s h = sharp b ℓ := by
  have hbal := maximizer_balance hb hl hs hh rfl hp hm
  have hr := radius_pos hb hl
  unfold sharp
  rw [eq_div_iff (by positivity)]
  rw [hs] at hbal ⊢
  field_simp at hbal
  linarith

/-- For the upper bound, attainment alone suffices. -/
theorem prob_energy_le (hb : 0 < b) (hl : 0 < ℓ) (hs : s = 2/(ℓ*(1+b^2)))
    (attain : ∃ h, Density h ∧ ∀ k, Density k → energy ℓ s k ≤ energy ℓ s h)
    (hh : Density h) : energy ℓ s h ≤ sharp b ℓ := by
  obtain ⟨g,hg,hm⟩ := attain
  refine (hm h hh).trans ?_
  rcases le_or_gt (energy ℓ s g) 0 with h0|hp
  · exact h0.trans (sharp_pos hb hl).le
  exact (maximizer_value hb hl hs hg hp hm).le

theorem potential_scale (ℓ r : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    potential ℓ (fun y => r * h y) x = r * potential ℓ h x := by
  unfold potential
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => mul_left_comm _ _ _

theorem energy_scale (ℓ s r : ℝ) (h : ℝ → ℝ) :
    energy ℓ s (fun y => r * h y) = r^2 * energy ℓ s h := by
  have scale (g : ℝ → ℝ) : (∫ x, r*h x * (r*g x)) = r^2 * ∫ x, h x * g x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by ring
  simp only [energy, potential_scale, scale]
  ring

theorem normalize_density (hn : ∀ᵐ x ∂volume, 0 ≤ h x) (hi : Integrable h)
    (h₂ : MemLp h 2 volume) (hp : 0 < ∫ x, h x) :
    Density (fun x => (∫ y, h y)⁻¹ * h x) := by
  constructor
  · filter_upwards [hn] with x hx using mul_nonneg (inv_pos.mpr hp).le hx
  · exact hi.const_mul _
  · rw [integral_const_mul, inv_mul_cancel₀ hp.ne']
  · have hs := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp h₂
    simp only [← pow_two, mul_pow]
    exact hs.const_mul _

/-- The energy bound for all nonnegative L¹ ∩ L² inputs.
Only the separate attainment lemma is needed. -/
theorem cert_energy (hb : 0 < b) (hl : 0 < ℓ) (hs : s = 2/(ℓ*(1+b^2)))
    (attain : ∃ g, Density g ∧ ∀ k, Density k → energy ℓ s k ≤ energy ℓ s g)
    (hn : ∀ᵐ x ∂volume, 0 ≤ h x) (hi : Integrable h) (h₂ : MemLp h 2 volume) :
    (∫ x, h x * potential ℓ h x) ≤ s * (∫ x, h x ^ 2) + sharp b ℓ * (∫ x, h x)^2 := by
  rcases (integral_nonneg_of_ae hn).eq_or_lt with hz | hp
  · have he := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz.symm
    have hz₁ : (∫ x, h x * potential ℓ h x) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [he] with x hx
      simp [show h x = 0 from hx]
    have hz₂ : (∫ x, h x ^ 2) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [he] with x hx
      simp [show h x = 0 from hx]
    simp [hz₁, hz₂, ← hz]
  · have hle := prob_energy_le hb hl hs attain (normalize_density hn hi h₂ hp)
    rw [energy_scale, inv_pow, inv_mul_le_iff₀ (pow_pos hp 2), energy] at hle
    simp only [pow_two]
    linarith

#print axioms sharp_pos
#print axioms maximizer_arc
#print axioms maximizer_balance
#print axioms maximizer_value
#print axioms prob_energy_le
#print axioms potential_scale
#print axioms energy_scale
#print axioms normalize_density
#print axioms cert_energy
#check cert_energy
end Unified.Theory07
