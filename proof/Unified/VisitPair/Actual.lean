import Unified.VisitPair.Fixed

/- Specialization to the two actual noises. At a fixed grid the only
visit estimate assumed is the one explicitly requested by the manuscript. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal
namespace Unified.VisitPair
open Local16
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw)

variable {Ω : Type*} [ms : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 ms} [F.IsComplete P] [F.IsRightContinuous]
    {X Y : Paths.Process Ω} {v v' : Paths.Field Ω} {μ ν : State}
    {γ h u k H C₂ C c e : ℝ}

def gridClaim (P : Measure Ω) (X Y : Paths.Process Ω) (m h u k H C₂ C c e : ℝ) :=
  c*bracket (fromGrid P X Y m h u k H C₂) - gridLoss P X Y m u k c e ≤
    bracket (toGrid P X Y m h u k H C c)

theorem white_grid {W : WhiteNoise P F} {b : Strong.Fixed 2}
    (x : WhitePath W b.scheme γ (μ+ν) X v) (y : WhitePath W b.scheme γ μ Y v')
    {ρ : Measure WhiteData} [IsProbabilityMeasure ρ]
    {K : Strong.Laws WhiteData} [IsMarkovKernel K] {f : Strong.Reader WhiteData}
    (hf : Strong.RepresentsFamily (WhiteLaw.{0} b.regular γ) ρ K f)
    (hz : 0 < total ν) (hu : 0 < u) (uh : u ≤ h) (hh : h ≤ 1)
    (hH : 0 < H) (hc : 0 < c) (he : 0 ≤ e)
    (ordinary : ∀ x ∈ centers, UnitFirst ρ (readAt f u.toNNReal) u k x H C₂ C c e) :
    gridClaim P X Y (total ν) h u k H C₂ C c e :=
  biased_grid (N:=fun t => Strong.futureWhite W (s₀ h t))
    (pair_of_paths (L:=.white W) (b:=b) x y) hz hu uh hh hH hc he
    (fun t _ => white_cut (b:=b) x y hf (s₀ h t) u.toNNReal) ordinary

theorem marked_grid {α : Stable.Index} {D : Stable.MarkedPRM α P F} {b : Strong.Fixed α.val}
    (x : MarkedPath D b.scheme γ (μ+ν) X v) (y : MarkedPath D b.scheme γ μ Y v')
    {ρ : Measure MarkedData} [IsProbabilityMeasure ρ]
    {K : Strong.Laws MarkedData} [IsMarkovKernel K] {f : Strong.Reader MarkedData}
    (hf : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K f)
    (hz : 0 < total ν) (hu : 0 < u) (uh : u ≤ h) (hh : h ≤ 1)
    (hH : 0 < H) (hc : 0 < c) (he : 0 ≤ e)
    (ordinary : ∀ x ∈ centers, UnitFirst ρ (readAt f u.toNNReal) u k x H C₂ C c e) :
    gridClaim P X Y (total ν) h u k H C₂ C c e :=
  biased_grid (N:=fun t => Group17.StableArray.futureArray D (s₀ h t))
    (pair_of_paths (L:=.marked D) (b:=b) x y) hz hu uh hh hH hc he
    (fun t _ => marked_cut (b:=b) x y hf (s₀ h t) u.toNNReal) ordinary

end Unified.VisitPair
