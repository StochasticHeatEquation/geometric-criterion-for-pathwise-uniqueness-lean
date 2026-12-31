import L08Weak.CMCutWalsh

/-! Restriction of the compensated integral on the very same PRM, all times. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open scoped NNReal ENNReal RealInnerProductSpace Unified.Theory15.AfterCut Unified.Conv
namespace DotCM.Mix
open Unified.Theory15.AfterCut SHEUnified.Group11

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : ℝ≥0 → Ω → ℝ → ℝ} {α : Stable.Index}

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {M : ℝ≥0 → Ω → Conv.Space} {N : ℝ≥0 → Ω → E 0 1}
  {p : Tail.Pred F H}

theorem cut_jump {D : Stable.MarkedPRM α P F}
    (p : Tail.Pred F H)
    (hf : ∀ᵐ ω ∂P, Tail.clock α.val 0 1 H ω ≠ ∞)
    (j : Tail.Jump Conv.basis D (Pair.heat 1 H) 0 1 univ M)
    (l : Tail.Jump (basis 0 1) D (cutNoise H) 0 1 univ N) :
    ∀ᵐ ω ∂P, ∀ t, cutOp (M t ω) = N t ω := by
  have he (i : indices 0 1) : ∀ᵐ ω ∂P, ∀ t,
      ⟪basis 0 1 i,cutOp (M t ω)⟫ = ⟪basis 0 1 i,N t ω⟫ := by
    have h := j.scalarize (Pair.heat_pred p 1) MeasurableSet.univ
      (Pair.heat_fin (zero_lt_one.trans α.property.1) hf) (cutOp.adjoint (basis 0 1 i))
    simp_rw [cut_heat_inner,ContinuousLinearMap.adjoint_inner_left] at h
    exact h.unique (l.2.2 i)
  filter_upwards [ae_all_iff.mpr he] with ω hw t
  apply (basis 0 1).repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,hw]

end DotCM.Mix
#check @DotCM.Mix.cut_jump
#print axioms DotCM.Mix.cut_jump
