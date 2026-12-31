import Unified.Theory06.VagueDensity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Unified.Theory06.Vague

/-- Two complementary chords of a convex power. -/
theorem power_chords {p x y a b : ℝ} (hp : 1 ≤ p) (px : 0 ≤ x)
    (l : x ≤ a) (r : a ≤ y) (pb : 0 ≤ b) (h : a+b ≤ x+y) :
    a^p + b^p ≤ x^p + y^p := by
  rcases (l.trans r).eq_or_lt with e|e
  · exact add_le_add (Real.rpow_le_rpow (px.trans l) (by linarith) (by linarith))
      (Real.rpow_le_rpow pb (by linarith) (by linarith))
  let u := (y-a)/(y-x)
  let v := (a-x)/(y-x)
  have d := sub_pos.mpr e
  have s : 0 ≤ u := div_nonneg (sub_nonneg.mpr r) d.le
  have t : 0 ≤ v := div_nonneg (sub_nonneg.mpr l) d.le
  have q : u+v = 1 := by unfold u v; field_simp; ring
  have m := (convexOn_rpow hp).2 (show x ∈ Ici (0:ℝ) from px)
    (show y ∈ Ici (0:ℝ) from px.trans (l.trans r)) s t q
  have n := (convexOn_rpow hp).2 (show y ∈ Ici (0:ℝ) from px.trans (l.trans r))
    (show x ∈ Ici (0:ℝ) from px) s t q
  have eq : u*x+v*y = a := by unfold u v; field_simp; ring
  have eq' : u*y+v*x = x+y-a := by unfold u v; field_simp; ring
  simp only [smul_eq_mul,eq,eq'] at m n
  have w := Real.rpow_le_rpow pb (show b ≤ x+y-a by linarith) (show 0 ≤ p by linarith)
  exact (add_le_add m (w.trans n)).trans_eq (by
    calc
      _ = (u+v)*(x^p+y^p) := by ring
      _ = _ := by rw [q,one_mul])

def absorb (p w x : ℝ) := (max (x^p-w) 0)^p⁻¹

theorem absorb_le {p w x : ℝ} (hp : 0 < p) (hw : 0 ≤ w) (hx : 0 ≤ x) :
    0 ≤ absorb p w x ∧ absorb p w x ≤ x := by
  exact ⟨Real.rpow_nonneg (le_max_right _ _) _,
    (Real.rpow_le_rpow (le_max_right _ _)
      (max_le (sub_le_self (x^p) hw) (Real.rpow_nonneg hx p))
      (inv_nonneg.mpr hp.le)).trans_eq (Real.rpow_rpow_inv hx hp.ne')⟩

theorem absorb_order {p w x y : ℝ} (hp : 0 < p) (u : p ≤ 1)
    (hw : 0 ≤ w) (hx : 0 ≤ x) (h : x ≤ y) :
    absorb p w x ≤ absorb p w y ∧ absorb p w y - absorb p w x ≤ y - x := by
  have q := Real.rpow_le_rpow hx h hp.le
  have m := max_le_max_left (0:ℝ) (sub_le_sub_right q w)
  rw [max_comm 0,max_comm 0] at m
  refine ⟨Real.rpow_le_rpow (le_max_right _ _) m (inv_nonneg.mpr hp.le),?_⟩
  have e : max (y^p-w) 0 + x^p ≤ max (x^p-w) 0 + y^p := by
    rcases le_total (y^p-w) 0 with l|l
    · rw [max_eq_right l]; linarith [le_max_right (x^p-w) 0]
    · rw [max_eq_left l]; linarith [le_max_left (x^p-w) 0]
  have a := power_chords (one_le_inv₀ hp |>.mpr u) (le_max_right (x^p-w) 0) m
    (max_le (sub_le_self _ hw) (Real.rpow_nonneg (hx.trans h) p)) (Real.rpow_nonneg hx p) e
  rw [Real.rpow_rpow_inv hx hp.ne',Real.rpow_rpow_inv (hx.trans h) hp.ne'] at a
  unfold absorb
  linarith only [a]

theorem absorb_contraction {p w x y : ℝ} (hp : 0 < p) (u : p ≤ 1)
    (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |absorb p w x - absorb p w y| ≤ |x-y| := by
  rcases le_total x y with h|h
  · obtain ⟨m,l⟩ := absorb_order hp u hw hx h
    rwa [abs_sub_comm,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr m),
      abs_of_nonneg (sub_nonneg.mpr h)]
  · obtain ⟨m,l⟩ := absorb_order hp u hw hy h
    rwa [abs_of_nonneg (sub_nonneg.mpr m),abs_of_nonneg (sub_nonneg.mpr h)]

def transform (γ : ℝ) (f g : ℝ → ℝ) (x : ℝ) :=
  absorb (1-γ) ((1-γ)*f x) (g x)

theorem transform_loc {γ : ℝ} (p : γ < 1) {f g : ℝ → ℝ}
    (c : Continuous f) (q : ∀ x, 0 ≤ f x) (b : positiveL1loc g) :
    positiveL1loc (transform γ f g) := by
  have h := sub_pos.mpr p
  have w : ∀ᵐ x ∂volume, 0 ≤ transform γ f g x ∧ transform γ f g x ≤ g x :=
    b.2.mono fun x hx => absorb_le h (mul_nonneg h.le (q x)) hx
  refine ⟨b.1.mono ?_ ?_,w.mono fun x hx => hx.1⟩
  · have m := b.1.aestronglyMeasurable.aemeasurable
    unfold transform absorb
    exact (((m.pow_const (1-γ)).sub (measurable_const.mul c.measurable).aemeasurable).max
      aemeasurable_const |>.pow_const (1-γ)⁻¹).aestronglyMeasurable
  · filter_upwards [w,b.2] with x hx px
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hx.1,abs_of_nonneg px]
    exact hx.2

theorem transform_limit {γ : ℝ} (p : γ < 1) (q : 0 ≤ γ) {f g : ℝ → ℝ}
    (cf : Continuous f) (nf : ∀ x, 0 ≤ f x) {s : ℕ → ℝ → ℝ}
    (a : ∀ n, positiveL1loc (s n)) (b : positiveL1loc g) (t : localL1 s g) :
    localL1 (fun n => transform γ f (s n)) (transform γ f g) := by
  intro k
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) (t k)
  let K := Icc (-(k:ℝ)) k
  have i {u : ℝ → ℝ} (h : positiveL1loc u) : Integrable u (volume.restrict K) :=
    h.1.integrableOn_isCompact isCompact_Icc
  refine integral_mono_ae ((i (transform_loc p cf nf (a n))).sub
    (i (transform_loc p cf nf b))).abs ((i (a n)).sub (i b)).abs ?_
  apply ae_restrict_of_ae
  filter_upwards [(a n).2,b.2] with x hx hy
  exact absorb_contraction (sub_pos.mpr p) (sub_le_self _ q)
    (mul_nonneg (sub_nonneg.mpr p.le) (nf x)) hx hy

end Unified.Theory06.Vague
