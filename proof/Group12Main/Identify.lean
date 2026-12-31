import Group12Main.Slice
import Group12Main.LaplaceCore
import Unified.DotTakeover.Zoom18.StateKernel
import Unified.DotTakeover.Zoom18.OpenResolvent
import Unified.ResolveIdentify
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
namespace SHEUnified.Group12.Slice
universe v
variable {K : Law} {α γ k b R L A d ε : ℝ} {μ ν : FM}


open SHEUnified.Group11
open scoped BoundedContinuousFunction

theorem facts (a : actualLaw.{0} K α γ) :
    Power.KernelFacts K (powerIndex α γ) := by
  rcases a with ⟨h,rfl,rfl,_⟩ | ⟨e,h,rfl,rfl,_⟩
  · exact Power.white_kernel h
  · exact Power.jump_kernel (a := e) h

end SHEUnified.Group12.Slice
end

#check SHEUnified.Group12.Slice.facts
#print axioms SHEUnified.Group12.Slice.facts
