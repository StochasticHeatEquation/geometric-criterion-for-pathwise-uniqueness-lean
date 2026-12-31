import Unified.Theory08.Curvature
import Unified.Theory08.Tests

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Unified.Theory08

variable {u B : ℝ → ℝ} {a b e z : ℝ}

theorem curvature_integrable (α : Stable.Index) (hu : ContDiffOn ℝ 2 u (Ici 0))
    {L : ℝ} (hL : ∀ x : ℝ, 0 < x → |(1+x)*deriv (deriv u) x| ≤ L) :
    IntegrableOn (fun x : ℝ => x^(1-α.val) * deriv (deriv u) x) (Ioi 0) := by
  let v := fun x : ℝ => x^(1-α.val) * deriv (deriv u) x
  have h1 := ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mp
    (hu.mono Ioi_subset_Ici_self)).2.2
  have hc : ContinuousOn v (Ioi 0) := by
    have h2 := ((contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).mp h1).2.2
    exact (continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt hx))).mul h2.continuousOn
  have h (x : ℝ) (hx : 0 < x) :
      |deriv (deriv u) x| ≤ L ∧ x * |deriv (deriv u) x| ≤ L := by
    have he := hL x hx
    rw [abs_mul,abs_of_pos (by positivity : 0 < 1+x),add_mul,one_mul] at he
    exact ⟨(le_add_of_nonneg_right (mul_nonneg hx.le (abs_nonneg _))).trans he,
      (le_add_of_nonneg_left (abs_nonneg _)).trans he⟩
  have hs : IntegrableOn v (Ioo 0 2) := by
    have hi : IntegrableOn (fun x : ℝ => x^(1-α.val)) (Ioo 0 2) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ) < 2)).mpr
        (by linarith [α.property.2])
    refine (hi.integrable.mul_const L).mono'
      ((hc.mono (show Ioo (0:ℝ) 2 ⊆ Ioi 0 from Ioo_subset_Ioi_self)).aestronglyMeasurable
        measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp only [v, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx.1 (1-α.val))]
    exact mul_le_mul_of_nonneg_left (h x hx.1).1 (Real.rpow_nonneg hx.1.le _)
  have ht : IntegrableOn v (Ioi 1) := by
    have hi : IntegrableOn (fun x : ℝ => x^(-α.val)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by linarith [α.property.1])
    refine (hi.integrable.mul_const L).mono'
      ((hc.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := lt_trans zero_lt_one hx
    simp only [v, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx' (1-α.val))]
    rw [show 1-α.val = -α.val+1 by ring, Real.rpow_add hx', Real.rpow_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h x hx').2 (Real.rpow_nonneg hx'.le _)
  apply (hs.union ht).mono_set
  intro x hx
  rcases lt_or_ge x 2 with hx2 | hx2
  · exact Or.inl ⟨hx,hx2⟩
  exact Or.inr (show 1 < x by linarith)

def LogBounds (B : ℝ → ℝ) :=
  ∃ M : ℝ, ∀ y : ℝ, 0 < y → |B y| ≤ M ∧ |delta B y| ≤ M ∧ |delta2 B y| ≤ M

/-- All hypotheses of the two integrations by parts are discharged directly
from the smoothness and logarithmic bounds of the scalar factor. -/
theorem Profile.ibp (h : Profile u B z a b e) (α : Stable.Index) (hz : 0 < z)
    (hb : ContDiffOn ℝ 2 B (Ioi 0)) (hlog : LogBounds B) :
    IntegrableOn (fun x => compError u x * Stable.density α x) (Ioi 0) ∧
    IntegrableOn (fun x : ℝ => x^(1-α.val) * deriv (deriv u) x) (Ioi 0) ∧
    levy α u = (∫ x in Ioi (0:ℝ), x^(1-α.val) * deriv (deriv u) x) /
      Real.Gamma (2-α.val) := by
  obtain ⟨M,hM⟩ := hlog
  have hu := h.regular hz hb
  have hl := h.linear hz (M := M) (fun y hy => (hM y hy).1)
  obtain ⟨L,hL⟩ := h.bounds hz hb hM
  have hi := curvature_integrable α hu (L := L) (fun x hx => (hL x hx).2)
  refine ⟨stable_integrable α hu hl, hi, levy_ibp α hu hl ⟨L + |rightD u 0|, ?_⟩ hi⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact (abs_sub _ _).trans (add_le_add (hL x hx).1 le_rfl)

/-- The common kernel before the substitution y = 1/(1+x). -/
def transformed (α : Stable.Index) (B : ℝ → ℝ) (z a b e x : ℝ) :=
  let s := z*(1+x)
  let y := 1/(1+x)
  x^(1-α.val) * (((delta2 B s - delta B s)*weight a b e y +
    2*delta B s*speed b e y + 2*e*y^2*B s) / (1+x))

def StableFormula (α : Stable.Index) (B : ℝ → ℝ) (z a b e : ℝ) (u : ℝ → ℝ) :=
  IntegrableOn (fun x => compError u x * Stable.density α x) (Ioi 0) ∧
  IntegrableOn (transformed α B z a b e) (Ioi 0) ∧
  levy α u = (∫ x in Ioi (0:ℝ), transformed α B z a b e x) / Real.Gamma (2-α.val)

theorem Profile.stable (h : Profile u B z a b e) (α : Stable.Index) (hz : 0 < z)
    (hb : ContDiffOn ℝ 2 B (Ioi 0)) (hlog : LogBounds B) :
    StableFormula α B z a b e u := by
  obtain ⟨hi,hj,he⟩ := h.ibp α hz hb hlog
  have eq : EqOn (fun x : ℝ => x^(1-α.val) * deriv (deriv u) x)
      (transformed α B z a b e) (Ioi 0) := by
    intro x hx
    change 0 < x at hx
    dsimp only [transformed]
    rw [← h.curvature hz hb hx, mul_div_cancel_left₀ _ (by positivity : 1+x ≠ 0)]
  exact ⟨hi, (integrableOn_congr_fun eq measurableSet_Ioi).mp hj,
    he.trans (congrArg (fun r : ℝ => r / Real.Gamma (2-α.val))
      (setIntegral_congr_fun measurableSet_Ioi eq))⟩

theorem stable_tests (α : Stable.Index) (hz : 0 < z)
    (hb : ContDiffOn ℝ 2 B (Ioi 0)) (hlog : LogBounds B)
    (n : Measure ℝ) [IsFiniteMeasure n] (t : ℝ) :
    StableFormula α B z 1 1 0 (relative (mass B) z n t) ∧
    StableFormula α B z (G n) (g t) 0 (relative (single B) z n t) ∧
    StableFormula α B z (C n) (2*f n t-C n) (C n-2*f n t+1) (relative (pair B) z n t) :=
  ⟨(mass_profile (n := n) hz t).stable α hz hb hlog,
    (single_profile (n := n) hz t).stable α hz hb hlog,
    (pair_profile (n := n) hz t).stable α hz hb hlog⟩

end Unified.Theory08
