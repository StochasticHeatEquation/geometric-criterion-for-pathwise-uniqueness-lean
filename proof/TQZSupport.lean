import TQZClosedFaces
import TQZAxes

/-! The original coefficients have compact support jointly in the three real
variables. In particular their bounds are independent of the stopping level,
the small lower face a, and the probability space. -/
noncomputable section
open MeasureTheory Set Filter Gen.Par.Physical
open scoped Topology ContDiff NNReal
namespace Unified.QuantZoom

variable {φ : ℝ → ℝ} {d a : ℝ}

theorem fixed_bump_support : tsupport bump ⊆ Icc (-1) 1 := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have n : bump x ≠ 0 := hx
  have e : x ^ 2 < 1 := lt_of_not_ge fun h => n (fixed_bump_edge x h).1
  constructor <;> nlinarith [sq_nonneg (x-1), sq_nonneg (x+1)]

private theorem bump_jets_out {x : ℝ} (h : x ∉ Icc (-1 : ℝ) 1) :
    bump x = 0 ∧ deriv bump x = 0 ∧ deriv (deriv bump) x = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra ne
    exact h (fixed_bump_support (subset_closure (show x ∈ Function.support bump from ne)))
  · by_contra ne
    exact h (fixed_bump_support (tsupport_deriv_subset
      (subset_closure (show x ∈ Function.support (deriv bump) from ne))))
  · by_contra ne
    exact h (fixed_bump_support (tsupport_deriv_subset (tsupport_deriv_subset
      (subset_closure (show x ∈ Function.support (deriv (deriv bump)) from ne)))))

theorem fixed_scale_out (hs : tsupport φ ⊆ Icc d 2) {h : ℝ} (hh : h ∉ Icc d 2) :
    φ h = 0 ∧ deriv φ h = 0 := by
  constructor
  · by_contra ne
    exact hh (hs (subset_closure (show h ∈ Function.support φ from ne)))
  · by_contra ne
    exact hh (hs (tsupport_deriv_subset
      (subset_closure (show h ∈ Function.support (deriv φ) from ne))))

theorem fixed_coeff_out (τ : ℝ) (hs : tsupport φ ⊆ Icc d 2) (p : Axes)
    (hp : p ∉ Icc d 2 ×ˢ Icc (1 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) :
    testA τ φ p = 0 ∧ testB φ p = 0 ∧ testF φ p = 0 := by
  by_cases h : p.1 ∈ Icc d 2
  · by_cases t : p.2.1 ∈ Icc (1 : ℝ) 3
    · obtain ⟨e,_,e'⟩ := bump_jets_out (x := p.2.2) (fun x => hp ⟨h,t,x⟩)
      simp [testA, testB, testF, χ, χs, χxx, e, e']
    · have ht : p.2.1-2 ∉ Icc (-1 : ℝ) 1 := by
        rintro ⟨l,r⟩
        exact t ⟨by linarith, by linarith⟩
      obtain ⟨e,e',_⟩ := bump_jets_out ht
      simp [testA, testB, testF, χ, χs, χxx, e, e']
  · obtain ⟨e,e'⟩ := fixed_scale_out hs h
    simp [testA, testB, testF, e, e']

theorem fixed_coeff_continuous (τ : ℝ) (hf : ContDiffOn ℝ ∞ φ (Ioi 0)) (hd : 0 < d)
    (hs : tsupport φ ⊆ Icc d 2) :
    Continuous (testA τ φ) ∧ Continuous (testB φ) ∧ Continuous (testF φ) := by
  have sm := fixed_smooth hf hd hs
  have dm := (contDiff_infty_iff_deriv.mp sm).2
  have c : Continuous (fun u : Axes => χ u.2) := chi_smooth.continuous.comp continuous_snd
  have d₁ := (contDiff_infty_iff_deriv.mp bump_smooth).2
  have d₂ := (contDiff_infty_iff_deriv.mp d₁).2
  have cs : Continuous (fun u : Axes => χs u.2) :=
    (d₁.continuous.comp ((continuous_fst.comp continuous_snd).sub continuous_const)).mul
      (bump_smooth.continuous.comp (continuous_snd.comp continuous_snd))
  have cx : Continuous (fun u : Axes => χxx u.2) :=
    (bump_smooth.continuous.comp ((continuous_fst.comp continuous_snd).sub continuous_const)).mul
      (d₂.continuous.comp (continuous_snd.comp continuous_snd))
  have f : Continuous (fun u : Axes => φ u.1) := sm.continuous.comp continuous_fst
  have g : Continuous (fun u : Axes => deriv φ u.1) := dm.continuous.comp continuous_fst
  exact ⟨((f.mul c).add (continuous_fst.mul (g.mul c))).add
      ((show Continuous (fun _ : Axes => τ) from continuous_const).mul (f.mul c)),
    continuous_fst.neg.mul (f.mul cs), (continuous_fst.neg.div_const 2).mul (f.mul cx)⟩

theorem fixed_coeff_bounds (τ : ℝ) (hf : ContDiffOn ℝ ∞ φ (Ioi 0)) (hd : 0 < d)
    (hs : tsupport φ ⊆ Icc d 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Axes, ‖testA τ φ p‖ ≤ C ∧
      ‖testB φ p‖ ≤ C ∧ ‖testF φ p‖ ≤ C := by
  let S := Icc d 2 ×ˢ Icc (1 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1
  have hc : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨ca,cb,cf⟩ := fixed_coeff_continuous τ hf hd hs
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuousOn ca.continuousOn
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn cb.continuousOn
  obtain ⟨F, hF⟩ := hc.exists_bound_of_continuousOn cf.continuousOn
  let C := max 0 (max A (max B F))
  have c : 0 ≤ C := le_max_left _ _
  refine ⟨C, c, fun p => ?_⟩
  by_cases hp : p ∈ S
  · exact ⟨(hA p hp).trans (le_max_of_le_right (le_max_left _ _)),
      (hB p hp).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))),
      (hF p hp).trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))⟩
  obtain ⟨ha,hb,hf'⟩ := fixed_coeff_out τ hs p hp
  simpa only [ha,hb,hf',norm_zero,and_self] using c

end Unified.QuantZoom
end
#print axioms Unified.QuantZoom.fixed_bump_support
#print axioms Unified.QuantZoom.fixed_scale_out
#print axioms Unified.QuantZoom.fixed_coeff_out
#print axioms Unified.QuantZoom.fixed_coeff_continuous
#print axioms Unified.QuantZoom.fixed_coeff_bounds
