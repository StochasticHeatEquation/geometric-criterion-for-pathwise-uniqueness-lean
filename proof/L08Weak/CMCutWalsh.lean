import L08Weak.CMRestriction

/-! Equality of the two continuous Walsh integrals under restriction. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open scoped NNReal ENNReal RealInnerProductSpace Unified.Theory15.AfterCut Unified.Conv
namespace DotCM.Mix
open Unified.Theory15.AfterCut SHEUnified.Group11

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : ℝ≥0 → Ω → ℝ → ℝ} {α : Stable.Index}

def cutNoise (H : ℝ≥0 → Ω → ℝ → ℝ) (s : ℝ≥0) (ω : Ω) (y : ℝ) : E 0 1 :=
  H s ω y • atom 0 1 s y

omit m in
theorem cut_heat_inner (x : E 0 1) (H : ℝ≥0 → Ω → ℝ → ℝ) (s : ℝ≥0) (ω : Ω) (y : ℝ) :
    ⟪cutOp.adjoint x,Pair.heat 1 H s ω y⟫ = ⟪x,cutNoise H s ω y⟫ := by
  rw [ContinuousLinearMap.adjoint_inner_left,cut_heat]
  rfl

omit m in
theorem cut_window (x : E 0 1) (H : ℝ≥0 → Ω → ℝ → ℝ) :
    (fun t ω y => ⟪cutOp.adjoint x,Tail.window 0 1 (Pair.heat 1 H) t ω y⟫) =
    (fun t ω y => ⟪x,Tail.window 0 1 (cutNoise H) t ω y⟫) := by
  funext t ω y
  by_cases ht : t ∈ Ioc (0:ℝ≥0) 1
  · simpa only [Tail.window,ite_eq_left ht] using cut_heat_inner x H t ω y
  simp [Tail.window,ht]

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {M : ℝ≥0 → Ω → Conv.Space} {N : ℝ≥0 → Ω → E 0 1}
  {p : Tail.Pred F H}

theorem cut_walsh {W : WhiteNoise P F}
    {hf : ∀ᵐ ω ∂P, Tail.clock 2 0 1 H ω ≠ ∞}
    {hp : Tail.Pred F (cutNoise H)}
    {hn : ∀ᵐ ω ∂P, Tail.clock 2 0 1 (cutNoise H) ω ≠ ∞}
    (j : Tail.Walsh W Conv.basis (Pair.heat_pred p 1) (Pair.heat_fin (by norm_num) hf) M)
    (l : Tail.Walsh W (basis 0 1) hp hn N) :
    ∀ᵐ ω ∂P, ∀ t, cutOp (M t ω) = N t ω := by
  have he (x : E 0 1) : ∀ᵐ ω ∂P, ∀ t, ⟪x,cutOp (M t ω)⟫ = ⟪x,N t ω⟫ := by
    have h := j.scalarize (cutOp.adjoint x)
    rw [cut_window] at h
    obtain ⟨_,_,h₁⟩ := h
    obtain ⟨_,_,h₂⟩ := l.scalarize x
    filter_upwards [h₁,h₂] with ω h₃ h₄ t
    rw [← ContinuousLinearMap.adjoint_inner_left,h₃,h₄]
  filter_upwards [ae_all_iff.mpr fun i => he (basis 0 1 i)] with ω hw t
  apply (basis 0 1).repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,hw]

end DotCM.Mix
#check @DotCM.Mix.cut_heat_inner
#print axioms DotCM.Mix.cut_heat_inner
#check @DotCM.Mix.cut_window
#print axioms DotCM.Mix.cut_window
#check @DotCM.Mix.cut_walsh
#print axioms DotCM.Mix.cut_walsh
