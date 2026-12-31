import Unified.Theory08.Integration

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Unified.Theory08

variable {u B : ℝ → ℝ} {z a b e x : ℝ}

def weight (a b e y : ℝ) := a*y + b*(1-y) + e*(1-y)^2
def speed (b e y : ℝ) := b + e*(1-y^2)

theorem weight_factor (a b e : ℝ) (hx : 0 < x) :
    weight a b e (1/(1+x)) = factor a b e x / (1+x) := by
  unfold weight factor
  field_simp
  ring

theorem speed_slope (b e : ℝ) (hx : 0 < x) :
    speed b e (1/(1+x)) = slope b e x := by
  unfold speed slope
  field_simp
  ring

theorem slope_deriv_pos (b e : ℝ) (hx : 0 < x) :
    HasDerivAt (slope b e) (2*e/(1+x)^3) x := by
  have h := hasDerivAt_id' x
  have d := h.const_add 1
  have q := (((h.const_mul 2).mul d).sub (h.pow 2)).fun_div (d.pow 2) (by dsimp; positivity)
  unfold slope
  convert (q.const_mul e).const_add b using 1
  norm_num
  field_simp
  ring

theorem Profile.tangent_pos (h : Profile u B z a b e) (hz : 0 < z)
    (hb : ContDiffOn ℝ 2 B (Ioi 0)) (hx : 0 < x) :
    deriv u x = tangent B z a b e x := by
  have hy : 0 < z*(1+x) := by positivity
  rw [← derivWithin_of_mem_nhds (f := u) (Ici_mem_nhds hx)]
  exact h.derivAt hx.le ((hb.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hy))

theorem Profile.velocity (h : Profile u B z a b e) (hz : 0 < z)
    (hb : ContDiffOn ℝ 2 B (Ioi 0)) (hx : 0 < x) :
    deriv u x = delta B (z*(1+x)) * weight a b e (1/(1+x)) +
      B (z*(1+x)) * speed b e (1/(1+x)) := by
  rw [h.tangent_pos hz hb hx, tangent, weight_factor a b e hx, speed_slope b e hx, delta]
  field_simp

theorem Profile.curvature (h : Profile u B z a b e) (hz : 0 < z)
    (hb : ContDiffOn ℝ 2 B (Ioi 0)) (hx : 0 < x) :
    (1+x) * deriv (deriv u) x =
      (delta2 B (z*(1+x)) - delta B (z*(1+x))) * weight a b e (1/(1+x)) +
      2 * delta B (z*(1+x)) * speed b e (1/(1+x)) +
      2 * e * (1/(1+x))^2 * B (z*(1+x)) := by
  have he : deriv u =ᶠ[𝓝 x] tangent B z a b e := by
    filter_upwards [Ioi_mem_nhds hx] with r hr
    exact h.tangent_pos hz hb hr
  have hB := (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mp hb
  have hy : 0 < z*(1+x) := by positivity
  have d := ((hasDerivAt_id' x).const_add 1).const_mul z
  have d1 := (hB.1.differentiableAt (Ioi_mem_nhds hy)).hasDerivAt.comp x d
  have d2 := ((hB.2.2.differentiableOn one_ne_zero).differentiableAt
    (Ioi_mem_nhds hy)).hasDerivAt.comp x d
  have dt := (((d2.mul_const z).mul (factor_deriv a b e x hx.le)).add
    (d1.mul (slope_deriv_pos b e hx))).congr_of_eventuallyEq he
  rw [dt.deriv, weight_factor a b e hx, speed_slope b e hx, delta2, delta]
  simp only [Function.comp_apply, mul_one]
  field_simp
  ring

theorem Profile.bounds (h : Profile u B z a b e) (hz : 0 < z)
    (hb : ContDiffOn ℝ 2 B (Ioi 0)) {M : ℝ}
    (hM : ∀ y : ℝ, 0 < y → |B y| ≤ M ∧ |delta B y| ≤ M ∧ |delta2 B y| ≤ M) :
    ∃ L : ℝ, ∀ x : ℝ, 0 < x → |deriv u x| ≤ L ∧ |(1+x)*deriv (deriv u) x| ≤ L := by
  have hc : Continuous (fun y => |weight a b e y| + |speed b e y| + |e*y^2|) := by
    unfold weight speed
    fun_prop
  obtain ⟨R,hR⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  have hm := (abs_nonneg _).trans (hM z hz).1
  refine ⟨2*M*R, fun x hx => ?_⟩
  let y := 1/(1+x)
  have hy : y ∈ Icc (0:ℝ) 1 := ⟨by unfold y; positivity,
    (div_le_iff₀ (by positivity : 0 < 1+x)).mpr (by linarith)⟩
  have hr := hR y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hr
  obtain ⟨h0,h1,h2⟩ := hM (z*(1+x)) (by positivity)
  rw [h.velocity hz hb hx, h.curvature hz hb hx]
  constructor
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc
      _ ≤ M * |weight a b e y| + M * |speed b e y| :=
        add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right h0 (abs_nonneg _))
      _ ≤ 2*M*R := by
        rw [← mul_add, mul_assoc]
        have hh : |weight a b e y| + |speed b e y| ≤ R :=
          le_trans (le_add_of_nonneg_right (abs_nonneg _)) hr
        have hp := (show 0 ≤ |weight a b e y| + |speed b e y| by positivity).trans hh
        exact (mul_le_mul_of_nonneg_left hh hm).trans (by linarith [mul_nonneg hm hp])
  · have hsub := (abs_sub (delta2 B (z*(1+x))) (delta B (z*(1+x)))).trans (add_le_add h2 h1)
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [show 2*e*(1/(1+x))^2 = 2*(e*y^2) by unfold y; ring]
    simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hr' := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*M by positivity)
    rw [abs_mul] at hr'
    refine le_trans ?_ hr'
    rw [mul_add (2*M) (|weight a b e y| + |speed b e y|), mul_add (2*M) |weight a b e y|]
    refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
      (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))) ?_
    · linarith only [hsub]
    · linarith only [h1]
    · have ha := mul_le_mul_of_nonneg_left h0 (show 0 ≤ |e| * |y^2| by positivity)
      unfold y at *
      linarith only [ha]

end Unified.Theory08
