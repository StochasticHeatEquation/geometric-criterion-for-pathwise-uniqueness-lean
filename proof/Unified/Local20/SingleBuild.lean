import Unified.Local20.SingleStep

/-! Strong solution of the compensated, fixed-upper-cut equation on the unit slab. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Single
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

open Cap (view)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {S : Set ℝ} {M : ℝ}

variable {η : ℝ≥0} {B R δ : ℝ} {b : Ω → Field} {H V : ℝ≥0 → Ω → ℝ → ℝ}
    {κ : Type*} {d : HilbertBasis κ ℝ Conv.Space}
    {L N : ℝ≥0 → Ω → Conv.Space}
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ Hilbert)

variable {c : ℝ≥0 → Ω → ℝ → ℝ} {W : Ω → Conv.Space}

structure Solution (d : HilbertBasis κ ℝ Conv.Space) (D : MarkedPRM a P F)
    (M : ℝ) (S : Set ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ) (W : Ω → Conv.Space)
    (H : ℝ≥0 → Ω → ℝ → ℝ) (L : ℝ≥0 → Ω → Conv.Space) : Prop where
  pred : PredictableField F H
  mem : ∀ᵐ ω ∂P, MemLp (view H ω) 2 slab
  jump : Tail.Jump d D (rawDriver (linearInput (view c) (view H))) 0 1 (region S) L
  mild : ∀ᵐ ω ∂P, (W ω + (L 1 ω - Cap.potential a M (linearInput (view c) (view H) ω)) :
    Conv.Space) =ᵐ[slab] view H ω

include e in
theorem construct [Countable κ] (d : HilbertBasis κ ℝ Conv.Space) (D : MarkedPRM a P F)
    (r : Params P F a M B R c S η δ) (hk : Known F (base η W))
    (hw : MemLp (base η W) 2 P) :
    ∃ H L, Solution d D M S c W H L ∧ energy P η H ≠ ∞ := by
  obtain ⟨H,Y,p,hf,⟨L,j,rfl⟩,he⟩ :=
    fixed (η := (η : ℝ)) (P := P) (F := F) (Step d D M η S c W)
      (fun _ px fx => step e d D r hk hw px fx)
      (fun _ _ px py f g hd _ _ j k => diff e r px py f g hd j k)
  refine ⟨H,L,⟨p,plain_mem p hf,j,?_⟩,hf⟩
  filter_upwards [he] with ω hω
  simp only [Pi.add_apply,Pi.sub_apply,base,image,fee,← map_sub,← map_add] at hω
  filter_upwards [hω,discount_ae η
    (W ω + (L 1 ω - Cap.potential a M (linearInput (view c) (view H) ω)))] with z h1 h2
  exact mul_left_cancel₀ (w_pos η z).ne' (h2.symm.trans h1)

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem represented (η : ℝ≥0) (h : Solution d D M S c W H L) :
    ∃ X, Step d D M η S c W H X ∧ Represents P η X H := by
  refine ⟨_,⟨L,h.jump,rfl⟩,?_⟩
  filter_upwards [h.mild] with ω hω
  simp only [Pi.add_apply,Pi.sub_apply,base,image,fee,← map_sub,← map_add]
  filter_upwards [hω,discount_ae η
    (W ω + (L 1 ω - Cap.potential a M (linearInput (view c) (view H) ω)))] with z h1 h2
  exact h2.trans (congrArg (fun x : ℝ => w η z * x) h1)

end Unified.Local20.Single
