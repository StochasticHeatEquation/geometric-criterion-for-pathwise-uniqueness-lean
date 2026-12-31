import DS5R20Detection
import L18A28Historical

open Unified
open Unified.Local17.Physical (orderedAlpha powerIndex)

namespace DS5.RealRows.Front.Actual
universe v
variable {γ τ : ℝ}

theorem detection (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (ret : ManyLog.Return.{v} (orderedAlpha i) γ τ)
    (hr : powerIndex (orderedAlpha i) γ + τ < 1) : Goal γ i :=
  detect_dual i hg ret hr L18Link19.Delivery.original_dual

#check @detection
#print axioms detection
end DS5.RealRows.Front.Actual
