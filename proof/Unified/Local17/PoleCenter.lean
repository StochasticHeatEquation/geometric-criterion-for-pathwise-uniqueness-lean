import Unified.Local17.WhitePole
import Unified.Local17.JumpRoot
import Unified.Local17.DriverUnit

/-! Integrability and centering under the solution's own filtration.
The root-clock transfer is applied to the original compensated integral. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical
open Poles

universe v
variable {S : ℝ≥0} {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {γ b d : ℝ} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {W : WhiteNoise P F} {a : Stable.Index} {D : Stable.MarkedPRM a P F}

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem pole_center {M : ℝ≥0 → Ω → ℝ} (h : Martingale M F P)
    (h0 : M 0 =ᵐ[P] 0) (t : ℝ≥0) :
    Integrable (M t) P ∧ (∫ ω, M t ω ∂P) = 0 := by
  have eq := h.setIntegral_eq (show (0:ℝ≥0) ≤ t from zero_le) MeasurableSet.univ
  rw [Measure.restrict_univ,integral_congr_ae h0] at eq
  exact ⟨h.integrable t,eq.symm.trans (integral_zero _ _)⟩

theorem white_centered (sol : Gaussian.Solution W γ μ X u) : whiteCenter W γ u := by
  intro ε he h l
  exact pole_center (pole_martingale sol (S:=1) zero_lt_one he 0 h l)
    (EventuallyEq.of_eq (localIntegral_spec W h l).2.1) 1

theorem jump_pole_martingale (sol : Stable.LocalSolution D γ μ X u) (hS : 0 < S) (hd : 0 < d)
    (x : ℝ) {I : ℝ≥0 → Ω → ℝ}
    (hi : Stable.Compensated D (Stable.timeMarkField γ u (Mild.onTime S
      (MildKernel.φ ((S:ℝ)+d) x))) I) : Martingale I F P :=
  Root16.root_martingale (H := fun ω s y => poleField S γ u d x s ω y)
    hi (jump_pole_root sol hS hd x)

theorem jump_pole_zero {S : ℝ≥0} {x : ℝ} {I : ℝ≥0 → Ω → ℝ}
    (hi : Stable.Compensated D (Stable.timeMarkField γ u
      (Mild.onTime S (MildKernel.φ ((S:ℝ)+d) x))) I) : I 0 =ᵐ[P] 0 := by
  have h0 : Stable.Compensated D (Stable.timeMarkField γ u
      (Mild.onTime 0 (MildKernel.φ ((S:ℝ)+d) x))) 0 := by
    have e : Stable.timeMarkField γ u (Mild.onTime 0 (MildKernel.φ ((S:ℝ)+d) x)) = 0 := by
      funext z
      simp [Stable.timeMarkField,Mild.onTime]
    rw [e]
    exact Stable.Compensated.zero D
  exact (jump_restrict (S:=S) zero_le hi h0).symm

theorem jump_centered (sol : Stable.LocalSolution D γ μ X u) : jumpCenter D γ u := by
  intro ε he I hi
  exact pole_center (jump_pole_martingale sol (S:=1) zero_lt_one he 0 hi)
    (jump_pole_zero (S:=1) (d:=ε) (x:=0) hi) 1

theorem jump_backward_pole (sol : Stable.LocalSolution D γ μ X u) (hS : 0 < S) (hd : 0 < d) (x : ℝ) :
    ∃ M : ℝ≥0 → Ω → ℝ, Martingale M F P ∧
      ∀ t : ℝ≥0, t ≤ S → ∀ᵐ ω ∂P, HeatStart.evolve (X t ω) ((S:ℝ)+d-t) x = M t ω := by
  have ht : (S:ℝ) < (S:ℝ)+d := by simpa using hd
  obtain ⟨I,hi,_⟩ := sol.smoothed S ht x
  have hm := jump_pole_martingale sol hS hd x hi
  refine ⟨_,(martingale_const F P (HeatStart.evolve μ ((S:ℝ)+d) x)).add hm,?_⟩
  intro t h1
  obtain ⟨J,hj,eq⟩ := sol.smoothed t ((NNReal.coe_le_coe.mpr h1).trans_lt ht) x
  filter_upwards [eq,jump_restrict h1 hi hj] with ω hω hs
  rw [hω,hs]
  rfl

end Unified.Local17.Physical

#check Unified.Local17.Physical.pole_center
#print axioms Unified.Local17.Physical.pole_center
#check Unified.Local17.Physical.white_centered
#print axioms Unified.Local17.Physical.white_centered
#check Unified.Local17.Physical.jump_pole_martingale
#print axioms Unified.Local17.Physical.jump_pole_martingale
#check Unified.Local17.Physical.jump_pole_zero
#print axioms Unified.Local17.Physical.jump_pole_zero
#check Unified.Local17.Physical.jump_centered
#print axioms Unified.Local17.Physical.jump_centered
#check Unified.Local17.Physical.jump_backward_pole
#print axioms Unified.Local17.Physical.jump_backward_pole
