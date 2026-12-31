import L07GraphRead
import L09RandomStep

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology AnyRank.Stability
namespace OrderChain.StabilityB.Bridge
open OrderChain.Smooth (Frame)
open OrderChain.Rank (H)
open AnyRank.Refinement (Time Ito)
open AnyRank.Caps.Channel (onWhite spatialProfile)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

/-- Discharge the step input with the L09 construction for the same noise. -/
theorem graphRead_actual07 (a : Frame) (W : WhiteNoise P F) : GraphRead a W :=
  graphRead a W (randomStep a W)

/-- Expanded per-test statement, with no RandomStep or convergence premise. -/
theorem graphRead_per_test07 (a : Frame) (W : WhiteNoise P F)
    (t : ℝ≥0) (c : Fin a.width → Time P) (Y : Ω → H)
    (hY : Ito (spatialProfile a) (onWhite a W) 0 t c Y) (h : H) :
    ∃ z : (elementarySubspace P F).topologicalClosure,
      (∀ᵐ r ∂volume, ∀ᵐ ω ∂P, ∀ᵐ y ∂volume,
        z.val (r,ω,y) = ∑ i, ⟪h,c i r ω⟫ * a.e i y) ∧
      ⇑(closureIntegral W z) =ᵐ[P] (fun ω => ⟪h,Y ω⟫) :=
  graphRead_actual07 a W t c Y hY h

#check @randomStep
#print axioms randomStep
#check @graphRead
#print axioms graphRead
#check @graphRead_actual07
#print graphRead_actual07
#print axioms graphRead_actual07
#check @graphRead_per_test07
#print axioms graphRead_per_test07
end OrderChain.StabilityB.Bridge
