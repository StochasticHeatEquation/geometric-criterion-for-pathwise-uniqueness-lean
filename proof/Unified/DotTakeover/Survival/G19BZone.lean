import Unified.DotTakeover.Survival.G19BAnalytic

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Pointwise
noncomputable section
namespace SHEUnified.Group19

variable {J : Set ℝ} {a t r R s j α l u c L : ℝ}

def middle (J : Set ℝ) (R r : ℝ) := collar J (7/2 * R * Real.sqrt r)

theorem middle_meas (J : Set ℝ) (R r : ℝ) : MeasurableSet (middle J R r) :=
  isOpen_Ioo.add_left.measurableSet

theorem middle_size (h : ∃ b, J ⊆ Icc b (b+Real.sqrt t)) (hr : r ≤ t) (hR : 4 ≤ R) :
    volume (middle J R r) ≠ ∞ ∧
    volume.real (middle J R r) ≤ (1+9*R)*Real.sqrt t := by
  obtain ⟨b,hb⟩ := h
  have p : 0 < R := by linarith
  obtain ⟨fin,bd⟩ := collar_volume hb (Real.sqrt_nonneg _)
    (by positivity : 0 ≤ 7/2*R*Real.sqrt r)
  refine ⟨fin,bd.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr) p.le,
    mul_nonneg p.le (Real.sqrt_nonneg t)]

theorem middle_fit (_hr : 0 < r) (hR : 4 ≤ R) (hs : s ≤ r)
    {y : ℝ} (hy : y ∈ middle J R r) :
    Ioo (y-Real.sqrt s) (y+Real.sqrt s) ⊆ collar J (4*R*Real.sqrt r) := by
  have p := mul_le_mul_of_nonneg_right hR (Real.sqrt_nonneg r)
  have q := Real.sqrt_le_sqrt hs
  intro x hx
  obtain ⟨z,hz,u,⟨hu,hv⟩,e⟩ := hy
  refine ⟨z,hz,x-z,⟨?_,?_⟩,by ring⟩ <;> linarith [hx.1,hx.2,Real.sqrt_nonneg r]

theorem middle_shift (ho : J.OrdConnected) (hr : 0 < r) (hR : 4 ≤ R)
    {y : ℝ} (hy : y ∉ middle J R r) :
    ∃ z : ℝ, z^2 = R^2*r/16 ∧
      (∀ x ∈ collar J (4*R*Real.sqrt (r/2)), z+x ∈ collar J (4*R*Real.sqrt r)) ∧
      ∀ x ∈ collar J (4*R*Real.sqrt (r/2)), z^2 ≤ z*(y-x) := by
  have p : 0 < R := by linarith
  have b := mul_le_mul_of_nonneg_left (half_sqrt_le hr) p.le
  have n := mul_pos p (Real.sqrt_pos.mpr hr)
  have fit : 4*R*Real.sqrt (r/2)+R*Real.sqrt r/4 ≤ 7/2*R*Real.sqrt r := by
    linarith only [b,n]
  obtain ⟨z,hz,c⟩ := collar_direction ho (by positivity) (by positivity) fit hy
  refine ⟨z,?_,collar_move (by rw [hz]; linarith only [fit,n]),c⟩
  rw [← sq_abs,hz,div_pow,mul_pow,Real.sq_sqrt hr.le]
  ring

theorem middle_lower (hr : 0 < r) (hR : 4 ≤ R) (hs : 0 < s) (hsr : s ≤ r)
    {y : ℝ} (hy : y ∈ middle J R r)
    {g : ℝ → ℝ} (hi : Integrable g) (nn : 0 ≤ g) (C : ℝ)
    (floor : ∀ x, |y-x| ≤ Real.sqrt s → C / Real.sqrt s ≤ g x) :
    2*C ≤ ∫ x in collar J (4*R*Real.sqrt r), g x := by
  let A := Ioo (y-Real.sqrt s) (y+Real.sqrt s)
  have p := Real.sqrt_pos.mpr hs
  have len : y-Real.sqrt s ≤ y+Real.sqrt s := by linarith
  let _ : IsFiniteMeasure (volume.restrict A) := by unfold A; infer_instance
  calc
    2*C = ∫ _x in A, C / Real.sqrt s := by
      rw [setIntegral_const,smul_eq_mul]
      unfold A
      rw [Real.volume_real_Ioo_of_le len]
      field_simp
      ring
    _ ≤ ∫ x in A, g x := by
      refine setIntegral_mono_on (integrable_const _) hi.integrableOn measurableSet_Ioo ?_
      exact fun x hx => floor x (abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩)
    _ ≤ _ := setIntegral_mono_set hi.integrableOn (ae_of_all _ nn)
      (ae_of_all _ fun _ hx => middle_fit hr hR hsr hy hx)

/-- The left density can be different from z. Only its mass bound on N is used. -/
theorem local_clock {μ : Measure ℝ} [IsFiniteMeasure μ] {N : Set ℝ}
    {f g z S : ℝ → ℝ}
    (ht : 0 < t) (hL : 0 < L) (hc : 0 < c) (hl : 0 < l) (hu : 0 ≤ u)
    (ha : a*(α-j) = (3-j)/2) (hj : 1 ≤ j)
    (fin : volume N ≠ ∞) (mN : MeasurableSet N) (len : volume.real N ≤ L*Real.sqrt t)
    (fi : Integrable f μ) (fn : 0 ≤ f) (gn : 0 ≤ g) (gone : ∀ y, g y ≤ 1)
    (far : ∀ y ∉ N, g y ≤ u * f y) (mass : μ.real N ≤ ∫ y in N, z y)
    (mz : Measurable z) (nz : 0 ≤ z) (hi : Integrable S) (ns : 0 ≤ S)
    (cmp : ∀ y ∈ N, (l*(t^a)⁻¹*c)^α * z y ^ j ≤ S y)
    (holder : ∀ (W : Measure ℝ) [IsFiniteMeasure W] (v : ℝ → ℝ),
      (∀ᵐ y ∂W, 0 ≤ v y) → Integrable v W → Integrable (fun y => v y ^ j) W →
      (∫ y, v y ∂W) ^ j ≤ (∫ y, v y ^ j ∂W) * W.real univ ^ (j-1)) :
    let H := (t^a)⁻¹ * ∫ y, f y ∂μ
    let G := (t^a)⁻¹ * ∫ y, g y ∂μ
    Real.exp (-(l*H)) * (max (G-u*H) 0)^j ≤
      t * (L^(j-1)/c^α) / l^α * (Real.exp (-(l*H)) * ∫ y, S y) := by
  have hp : 0 ≤ (t^a)⁻¹ := by positivity
  have up := (local_excess_bound mN hp hu fi fn gn gone far).trans (mul_le_mul_of_nonneg_left mass hp)
  have comp : ∀ᵐ y ∂volume.restrict N, (l*(t^a)⁻¹*c)^α * z y ^ j ≤ S y :=
    (ae_restrict_mem mN).mono cmp
  exact calibrated_charge ht hL hc hl (Real.exp_pos _).le ha hj (le_max_right _ _) up nz
    (rate_from_density fin len (by positivity) hj mz nz hi ns comp holder)

end SHEUnified.Group19
end

#check @SHEUnified.Group19.middle
#print axioms SHEUnified.Group19.middle
#check @SHEUnified.Group19.middle_meas
#print axioms SHEUnified.Group19.middle_meas
#check @SHEUnified.Group19.middle_size
#print axioms SHEUnified.Group19.middle_size
#check @SHEUnified.Group19.middle_fit
#print axioms SHEUnified.Group19.middle_fit
#check @SHEUnified.Group19.middle_shift
#print axioms SHEUnified.Group19.middle_shift
#check @SHEUnified.Group19.middle_lower
#print axioms SHEUnified.Group19.middle_lower
#check @SHEUnified.Group19.local_clock
#print axioms SHEUnified.Group19.local_clock
