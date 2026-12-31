import Unified.Local20.SingleMain

/-! Same-driver uniqueness at every lower cutoff, without any global
square moments, in the class of predictable pathwise square-integrable
mild solutions. This is the common entry for the fixed-cap results. -/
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

include e in
theorem same_driver [Countable κ] (hm : 0 < M) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hb : Coefficient P B (view c)) (hr : Supported P R (view c)) (pc : PredictableField F c)
    (hs : MeasurableSet S) (hu : S ⊆ Ioc 0 M)
    (h : Solution d D M S c W H L) (k : Solution d D M S c W V N) :
    ∀ᵐ ω ∂P, view H ω =ᵐ[slab] view V ω := by
  obtain ⟨δ,_,hδ,η,hd⟩ := choose_discount a hm B R
  have r : Params P F a M B R c S η δ := ⟨hm,hB,hR,hb,hr,pc,hs,hu,hd,hδ⟩
  exact path_unique e r h k

end Unified.Local20.Single
