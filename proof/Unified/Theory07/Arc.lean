import Unified.Theory07.Contact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Prod

open MeasureTheory Set Filter Real
open scoped NNReal
noncomputable section
namespace Unified.Theory07

variable {b ℓ s m : ℝ}

def radius (b ℓ : ℝ) := (π - arctan b)/(b*ℓ)

def arc (b ℓ m c x : ℝ) :=
  m + m/b^2 * (1 + cos (b*ℓ*(x-c)) / cos (arctan b))

def speed (b ℓ m c x : ℝ) :=
  -(m/b^2) * (b*ℓ) * sin (b*ℓ*(x-c)) / cos (arctan b)

theorem radius_pos (hb : 0 < b) (hl : 0 < ℓ) : 0 < radius b ℓ :=
  div_pos (by linarith [arctan_lt_pi_div_two b, pi_pos]) (mul_pos hb hl)

theorem phase_radius (hb : 0 < b) (hl : 0 < ℓ) :
    b*ℓ*radius b ℓ = π - arctan b := mul_div_cancel₀ _ (mul_pos hb hl).ne'

theorem arc_ends (hb : 0 < b) (hl : 0 < ℓ) (m c : ℝ) :
    arc b ℓ m c (c-radius b ℓ) = m ∧ speed b ℓ m c (c-radius b ℓ) = ℓ*m ∧
    arc b ℓ m c (c+radius b ℓ) = m ∧ speed b ℓ m c (c+radius b ℓ) = -ℓ*m := by
  have hc := (cos_arctan_pos b).ne'
  have ht : sin (arctan b) = b * cos (arctan b) := by
    rw [sin_arctan, cos_arctan]; ring
  simp only [arc, speed, sub_sub_cancel_left, add_sub_cancel_left, mul_neg,
    phase_radius hb hl, cos_neg, sin_neg, cos_pi_sub, sin_pi_sub, ht]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

theorem arc_above (hb : 0 < b) (hl : 0 < ℓ) (hm : 0 < m) {c x : ℝ}
    (hx : x ∈ Icc (c-radius b ℓ) (c+radius b ℓ)) : m ≤ arc b ℓ m c x := by
  have hph : |b*ℓ*(x-c)| ≤ π - arctan b := by
    rw [abs_mul, abs_of_pos (mul_pos hb hl), ← phase_radius hb hl]
    apply mul_le_mul_of_nonneg_left _ (mul_pos hb hl).le
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hcos := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by
    linarith [arctan_pos.mpr hb] : π - arctan b ≤ π) hph
  rw [cos_abs, cos_pi_sub] at hcos
  apply le_add_of_nonneg_right
  apply mul_nonneg (by positivity)
  rw [← neg_le_iff_add_nonneg, ← neg_div, div_le_iff₀ (cos_arctan_pos b)]
  linarith

theorem arc_strict (hb : 0 < b) (hl : 0 < ℓ) (hm : 0 < m) {c x : ℝ}
    (hx : x ∈ Ioo (c-radius b ℓ) (c+radius b ℓ)) : m < arc b ℓ m c x := by
  have hph : |b*ℓ*(x-c)| < π - arctan b := by
    rw [abs_mul, abs_of_pos (mul_pos hb hl), ← phase_radius hb hl]
    apply mul_lt_mul_of_pos_left _ (mul_pos hb hl)
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have hcos := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by
    linarith [arctan_pos.mpr hb] : π - arctan b ≤ π) hph
  rw [cos_abs, cos_pi_sub] at hcos
  apply lt_add_of_pos_right
  apply mul_pos (by positivity)
  have ht : -1 < cos (b*ℓ*(x-c)) / cos (arctan b) :=
    (lt_div_iff₀ (cos_arctan_pos b)).mpr (by linarith)
  linarith

theorem arc_deriv (b ℓ m c x : ℝ) : HasDerivAt (arc b ℓ m c) (speed b ℓ m c x) x := by
  have hd := ((hasDerivAt_id' x).sub_const c).const_mul (b*ℓ)
  convert (((hd.cos.div_const (cos (arctan b))).const_add 1).const_mul (m/b^2)).const_add m using 1 <;> try rfl
  unfold speed
  ring

theorem speed_deriv (hb : 0 < b) (hl : 0 < ℓ) (m c x : ℝ) :
    HasDerivAt (speed b ℓ m c) (ℓ^2*m - (b*ℓ)^2*(arc b ℓ m c x - m)) x := by
  have hd := ((hasDerivAt_id' x).sub_const c).const_mul (b*ℓ)
  convert (hd.sin.const_mul (-(m/b^2)*(b*ℓ))).div_const (cos (arctan b)) using 1 <;> try rfl
  unfold arc
  have hc := (cos_arctan_pos b).ne'
  field_simp
  ring

def flow (ℓ s m : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, ℓ^2*p.1 - (2*ℓ/s)*max (p.1-m) 0)

theorem flow_lipschitz (ℓ s m : ℝ) : ∃ K, LipschitzWith K (flow ℓ s m) := by
  have scale (a : ℝ) : LipschitzWith ‖a‖₊ (fun x : ℝ => a*x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, ← mul_sub, abs_mul, coe_nnNorm, Real.norm_eq_abs, le_refl]
  have hf : LipschitzWith 1 (Prod.fst : ℝ × ℝ → ℝ) := LipschitzWith.prod_fst
  have hg := (hf.sub (LipschitzWith.const m)).max_const 0
  exact ⟨_, LipschitzWith.prod_snd.prodMk (((scale (ℓ^2)).comp hf).sub
    ((scale (2*ℓ/s)).comp hg))⟩

theorem arc_flow (hb : 0 < b) (hl : 0 < ℓ) (hm : 0 < m)
    (hs : s = 2/(ℓ*(1+b^2))) {c x : ℝ}
    (hx : x ∈ Icc (c-radius b ℓ) (c+radius b ℓ)) :
    HasDerivAt (fun y => (arc b ℓ m c y, speed b ℓ m c y))
      (flow ℓ s m (arc b ℓ m c x, speed b ℓ m c x)) x := by
  have hd := (arc_deriv b ℓ m c x).prodMk (speed_deriv hb hl m c x)
  convert hd using 1
  simp only [flow, max_eq_left (sub_nonneg.mpr (arc_above hb hl hm hx)), hs, Prod.mk.injEq]
  exact ⟨trivial, by field_simp; ring⟩

theorem match_arc (hb : 0 < b) (hl : 0 < ℓ) (hm : 0 < m)
    (hs : s = 2/(ℓ*(1+b^2))) {f v : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (v x) x ∧
      HasDerivAt v (ℓ^2 * f x - 2*ℓ*(max (f x - m) 0 / s)) x)
    {c : ℝ} (ha : f (c-radius b ℓ) = m) (hv : v (c-radius b ℓ) = ℓ*m) :
    EqOn (fun x => (f x, v x)) (fun x => (arc b ℓ m c x, speed b ℓ m c x))
      (Icc (c-radius b ℓ) (c+radius b ℓ)) := by
  obtain ⟨K,hK⟩ := flow_lipschitz ℓ s m
  have hf (x : ℝ) : HasDerivAt (fun y => (f y,v y)) (flow ℓ s m (f x,v x)) x := by
    unfold flow
    dsimp only
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact (hd x).1.prodMk (hd x).2
  obtain ⟨h₁,h₂,-⟩ := arc_ends hb hl m c
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => flow ℓ s m)
    (s := fun _ => univ) (K := K) (fun _ _ => hK.lipschitzOnWith)
    (fun x _ => (hf x).continuousAt.continuousWithinAt)
    (fun x _ => (hf x).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (fun x hx => (arc_flow hb hl hm hs hx).continuousAt.continuousWithinAt)
    (fun x hx => (arc_flow hb hl hm hs ⟨hx.1,hx.2.le⟩).hasDerivWithinAt)
    (fun _ _ => mem_univ _) ?_
  exact Prod.ext (ha.trans h₁.symm) (hv.trans h₂.symm)

#print axioms radius_pos
#print axioms phase_radius
#print axioms arc_ends
#print axioms arc_above
#print axioms arc_strict
#print axioms arc_deriv
#print axioms speed_deriv
#print axioms flow_lipschitz
#print axioms arc_flow
#print axioms match_arc
#check match_arc
end Unified.Theory07
