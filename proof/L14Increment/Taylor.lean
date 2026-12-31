import L14Increment.Compensator
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}


theorem psi_deriv (x : ℝ) : HasDerivAt psi (1-Real.exp (-x)) x := by
  have h := (((hasDerivAt_id' x).neg.exp.sub_const 1).add (hasDerivAt_id' x))
  convert h using 1
  · rfl
  simp only [Pi.neg_apply]
  ring

theorem psi_mono : MonotoneOn psi (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) (f':=fun x => 1-Real.exp (-x))
    (by unfold psi; fun_prop) (fun x _ => (psi_deriv x).hasDerivWithinAt) ?_
  intro x hx
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mem_Ici.mp (interior_subset hx))))

theorem scalar_lower {f g : ℝ → ℝ} (d : ∀ x, HasDerivAt f (g x) x)
    (p : ∀ x, 0 ≤ x → 0 ≤ g x) (e : f 0 = 0) {x : ℝ} (h : 0 ≤ x) : 0 ≤ f x := by
  have m : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) (f':=g)
      (continuous_iff_continuousAt.mpr (fun x => (d x).continuousAt)).continuousOn
      (fun x _ => (d x).hasDerivWithinAt) (fun x h => p x (interior_subset h))
  exact e.ge.trans (m (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h)

theorem psi_upper {x : ℝ} (h : 0 ≤ x) : psi x ≤ x^2/2 := by
  have d (t : ℝ) : HasDerivAt (fun y => y^2/2 - psi y) (psi t) t := by
    convert (((hasDerivAt_id' t).pow 2).div_const (2:ℝ)).sub (psi_deriv t) using 1
    unfold psi
    ring
  exact sub_nonneg.mp (scalar_lower d (fun x _ => Band.psi_pos x) (by simp [psi]) h)

theorem psi_lower {x : ℝ} (h : 0 ≤ x) : (1-x)*(x^2/2) ≤ psi x := by
  have d (t : ℝ) : HasDerivAt (fun y => psi y - (1-y)*(y^2/2)) (3*t^2/2 - psi t) t := by
    convert (psi_deriv t).sub (((hasDerivAt_id' t).const_sub 1).mul
      (((hasDerivAt_id' t).pow 2).div_const (2:ℝ))) using 1
    unfold psi
    simp only [Pi.pow_apply]
    ring
  exact sub_nonneg.mp (scalar_lower d (fun t ht => by nlinarith [psi_upper ht]) (by simp [psi]) h)

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.psi_mono
#print axioms SHEUnified.L14Increment.psi_upper
#print axioms SHEUnified.L14Increment.psi_lower
