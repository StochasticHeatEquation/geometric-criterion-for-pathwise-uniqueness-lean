import ReactionCap27

/- Uniform signed generator comparison on a fixed finite lattice.
   The unscaled space, time and site weights match Laplace30.Lattice. -/
noncomputable section
open MeasureTheory Real Filter Set
open Unified.Theory14.Dual Unified.Laplace30 Unified.Laplace30.Lattice
open scoped NNReal ENNReal Topology
namespace Unified.Hit27.Reaction

variable {D : Finset ℤ} {T : ℝ≥0} {δ B : ℝ}

def signed (L : Model D) (d : ℝ → ℝ) (u w : Profile) :=
  L.l * laplace L u w * ∑ i ∈ D, L.e i * (w i)^L.α * d (u i)

theorem signed_upper (L : Model D) (d : ℝ → ℝ) (hδ : 0 < δ) (hB : 0 < B)
    (hb : ∀ t : ℝ, 0 ≤ t → t^L.α * exp (-L.l*t) ≤ B)
    (hr : ∀ x : ℝ, 0 ≤ x → d x ≤ δ*x^L.α)
    {u w : Profile} (hu : u ∈ cone D) (hw : w ∈ cone D) :
    signed L d u w ≤ L.l * (D.card * (δ * B)) := by
  unfold signed
  rw [mul_assoc, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ L.hl.le
  rw [show (D.card : ℝ) * (δ * B) = ∑ _i ∈ D, δ * B by
    rw [Finset.sum_const, nsmul_eq_mul]]
  refine Finset.sum_le_sum fun i hi => ?_
  have hwi := hw i hi
  have hui := hu i hi
  have he : 0 < laplace L u w := exp_pos _
  rcases L.binary i hi with h | h
  · rw [h,zero_mul,zero_mul,mul_zero]
    exact (mul_pos hδ hB).le
  rw [h,one_mul]
  have hsingle : u i * w i ≤ ∑ j ∈ D, u j * w j :=
    Finset.single_le_sum (f := fun j => u j * w j) (fun j hj => mul_nonneg (hu j hj) (hw j hj)) hi
  have hex : laplace L u w ≤ exp (-L.l*(u i*w i)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsingle (neg_nonpos.mpr L.hl.le))
  calc
    _ ≤ laplace L u w * (w i ^ L.α * (δ * u i ^ L.α)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hr _ hui) (Real.rpow_nonneg hwi _)) he.le
    _ = δ * ((u i*w i)^L.α * laplace L u w) := by rw [Real.mul_rpow hui hwi]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hex (Real.rpow_nonneg (mul_nonneg hui hwi) _)).trans
        (hb _ (mul_nonneg hui hwi))) hδ.le

theorem signed_abs (L : Model D) (d : ℝ → ℝ) (hδ : 0 < δ) (hB : 0 < B)
    (hb : ∀ t : ℝ, 0 ≤ t → t^L.α * exp (-L.l*t) ≤ B)
    (hr : ∀ x : ℝ, 0 ≤ x → |d x| ≤ δ*x^L.α)
    {u w : Profile} (hu : u ∈ cone D) (hw : w ∈ cone D) :
    |signed L d u w| ≤ L.l * (D.card * (δ * B)) := by
  have h₁ := signed_upper L d hδ hB hb
    (fun x hx => (le_abs_self _).trans (hr x hx)) hu hw
  have h₂ := signed_upper L (fun x => -d x) hδ hB hb
    (fun x hx => (neg_le_abs _).trans (hr x hx)) hu hw
  have he : signed L (fun x => -d x) u w = -signed L d u w := by
    simp only [signed,mul_neg,Finset.sum_neg_distrib]
  rw [he] at h₂
  exact abs_le.mpr ⟨by linarith,h₁⟩

/-- An actual occupation identity, possibly stopped before T. Initial
    values and terminal discrepancies are kept outside the integral. -/
def Equation (L : Model D) (T : ℝ≥0) (d : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ π₁ : Measure (Profile × Profile), IsFiniteMeasure π₁ ∧ π₁.real univ ≤ T ∧
    (∀ᵐ p ∂π₁, p.1 ∈ cone D ∧ p.2 ∈ cone D) ∧
    Integrable (fun p => signed L d p.1 p.2) π₁ ∧
    a - b = ∫ p, signed L d p.1 p.2 ∂π₁

theorem Equation.bound {L : Model D} {d : ℝ → ℝ} {a b : ℝ} (h : Equation L T d a b)
    (hδ : 0 < δ) (hB : 0 < B)
    (hb : ∀ t : ℝ, 0 ≤ t → t^L.α * exp (-L.l*t) ≤ B)
    (hr : ∀ x : ℝ, 0 ≤ x → |d x| ≤ δ*x^L.α) :
    |a-b| ≤ (T:ℝ) * (L.l * (D.card * (δ * B))) := by
  obtain ⟨π₁,hfin,hm,hp,hi,he⟩ := h
  letI := hfin
  have hbound : ∀ᵐ p ∂π₁, ‖signed L d p.1 p.2‖ ≤ L.l * (D.card * (δ * B)) := by
    filter_upwards [hp] with p hpos
    rw [Real.norm_eq_abs]
    exact signed_abs L d hδ hB hb hr hpos.1 hpos.2
  rw [he,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hi.norm (integrable_const _) hbound).trans ?_)
  rw [integral_const, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right hm
    (mul_nonneg L.hl.le (mul_nonneg (Nat.cast_nonneg _) (mul_pos hδ hB).le))

/-- Quantitative comparison, including either parameter endpoint. -/
theorem finite_price {L : Model D} {ξ γ a b : ℝ} {F : ℝ → ℝ}
    (hk : Represents L.κ ξ L.α γ) (hξ : 0 < ξ) (ha' : L.α ≤ 2)
    (hg : 1/L.α ≤ γ) (hu : γ < 1)
    (n : ℕ) (hc : Matches ξ L.α γ ((n:ℝ)+1) F)
    (hB : 0 < B) (hb : ∀ t : ℝ, 0 ≤ t → t^L.α * exp (-L.l*t) ≤ B)
    (h : Equation L T (fun r => F r - truncated L.κ n r) a b) :
    |a-b| ≤ (T:ℝ) * (L.l * (D.card * ((4 * ((n:ℝ)+1)^(-(L.α-γ*L.α))) * B))) := by
  have ha0 : 0 < L.α := zero_lt_one.trans L.hα
  have hg0 := lt_of_lt_of_le (by positivity : 0 < 1/L.α) hg
  exact h.bound (δ := 4 * ((n:ℝ)+1)^(-(L.α-γ*L.α))) (by positivity) hB hb
    (fun _ hr => rate_signed hk hξ L.hα ha' hg0 hu n hc hr)

end Unified.Hit27.Reaction
