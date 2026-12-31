import Unified.Local20.RestrictHeat
import Unified.Local20.RawClock

/-! Intertwining on the original noise and filtration. Scalar tests use
the adjoint of restriction, with no choice of a new noise or coupling. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local20
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : Ω → Field} {M : ℝ≥0 → Ω → Conv.Space} {L : ℝ≥0 → Ω → Hilbert}
    {ι κ : Type*} {e : HilbertBasis ι ℝ Hilbert} {d : HilbertBasis κ ℝ Conv.Space}

omit m in
theorem restrict_driver (H : Ω → Field) (s : ℝ≥0) (ω : Ω) (z : ℝ) :
    restrictHeat (rawDriver H s ω z) = driver H s ω z := by
  rw [rawDriver,map_smul,restrictHeat_atom]
  rfl

private theorem by_coordinates [Countable ι] (e : HilbertBasis ι ℝ Hilbert)
    (h : ∀ i, ∀ᵐ ω ∂P, ∀ t, ⟪restrictHeat.adjoint (e i),M t ω⟫_ℝ = ⟪e i,L t ω⟫_ℝ) :
    ∀ᵐ ω ∂P, ∀ t, restrictHeat (M t ω) = L t ω := by
  filter_upwards [ae_all_iff.mpr h] with ω hw t
  apply e.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
    ← ContinuousLinearMap.adjoint_inner_left]
  exact hw i t

variable [Countable ι] [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

theorem walsh_commute {W : WhiteNoise P F} {p : Tail.Pred F (readField H)}
    {hf : ∀ᵐ ω ∂P, Tail.clock 2 0 1 (rawDriver H) ω ≠ ∞}
    {hg : ∀ᵐ ω ∂P, Tail.clock 2 0 1 (driver H) ω ≠ ∞}
    (hM : Tail.Walsh W d (raw_pred p) hf M) (hL : Tail.Walsh W e (driver_pred p) hg L) :
    ∀ᵐ ω ∂P, ∀ t, restrictHeat (M t ω) = L t ω := by
  apply by_coordinates e
  intro i
  have he : (fun s ω z => ⟪restrictHeat.adjoint (e i),
      Tail.window 0 1 (rawDriver H) s ω z⟫_ℝ) =
      (fun s ω z => ⟪e i,Tail.window 0 1 (driver H) s ω z⟫_ℝ) := by
    funext s ω z
    simp only [Tail.window,ContinuousLinearMap.adjoint_inner_left]
    split <;> simp [restrict_driver]
  have hr := hM.scalarize (restrictHeat.adjoint (e i))
  rw [he] at hr
  obtain ⟨_,_,hm⟩ := hr
  obtain ⟨_,_,hl⟩ := hL.scalarize (e i)
  filter_upwards [hm,hl] with ω h₁ h₂ t using (h₁ t).trans (h₂ t).symm

theorem jump_commute_set {A : Set Stable.Point} (hA : MeasurableSet A) {α : Stable.Index} {D : Stable.MarkedPRM α P F}
    (p : Tail.Pred F (readField H))
    (hf : ∀ᵐ ω ∂P, Tail.clock α.val 0 1 (rawDriver H) ω ≠ ∞)
    (hg : ∀ᵐ ω ∂P, Tail.clock α.val 0 1 (driver H) ω ≠ ∞)
    (hM : Tail.Jump d D (rawDriver H) 0 1 A M)
    (hL : Tail.Jump e D (driver H) 0 1 A L) :
    ∀ᵐ ω ∂P, ∀ t, restrictHeat (M t ω) = L t ω := by
  apply by_coordinates e
  intro i
  have hr := hM.scalarize (raw_pred p) hA hf (restrictHeat.adjoint (e i))
  have he : (fun ω s z => ⟪restrictHeat.adjoint (e i),rawDriver H s ω z⟫_ℝ) =
      (fun ω s z => ⟪e i,driver H s ω z⟫_ℝ) := by
    funext ω s z
    rw [ContinuousLinearMap.adjoint_inner_left, restrict_driver]
  rw [he] at hr
  exact hr.unique (hL.scalarize (driver_pred p) hA hg (e i))

theorem jump_commute {α : Stable.Index} {D : Stable.MarkedPRM α P F}
    (p : Tail.Pred F (readField H))
    (hf : ∀ᵐ ω ∂P, Tail.clock α.val 0 1 (rawDriver H) ω ≠ ∞)
    (hg : ∀ᵐ ω ∂P, Tail.clock α.val 0 1 (driver H) ω ≠ ∞)
    (hM : Tail.Jump d D (rawDriver H) 0 1 univ M)
    (hL : Tail.Jump e D (driver H) 0 1 univ L) :
    ∀ᵐ ω ∂P, ∀ t, restrictHeat (M t ω) = L t ω :=
  jump_commute_set MeasurableSet.univ p hf hg hM hL

end Unified.Local20

#check Unified.Local20.walsh_commute
#check Unified.Local20.jump_commute
#print axioms Unified.Local20.walsh_commute
#print axioms Unified.Local20.jump_commute
#print axioms Unified.Local20.jump_commute_set
