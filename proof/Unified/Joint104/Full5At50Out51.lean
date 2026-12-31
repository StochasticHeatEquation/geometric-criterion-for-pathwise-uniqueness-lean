import Unified.Joint104.Full5At50Grid
import Unified.Joint104.Beta5At51
import Unified.Joint104.RowMeasure

namespace Joint104.Control.Full5At50
open Literal Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 1500000000
set_option Elab.async false
set_option pp.maxSteps 96

open Literal.Parameter.Beta5At51
private theorem replay51 : (candidate data4 base50 vector50 70 0 == values) = true ∧
    configCharges data4 base50 vector50 70 cfg := by
  unfold configCharges
  rw [parameterCharge_eq rawPeak50,reduceRows]
  decide +kernel

theorem aligned51 : sameGrid data4 base50 vector50 70 0 values = true ∧
    configCharges data4 base50 vector50 70 cfg :=
  ⟨linkedCandidate (by decide +kernel) replay51.1,replay51.2⟩

theorem result51 : PositivePanel box5 Local.inputs[4] data4 Leaves.box05 51 :=
  splitPanel (l := Leaves.leaf8_19) (u := Leaves.leaf8_20) (xs := tensor) (i := 0) (start := 50)
    (by decide) (by decide) rfl allProducts aligned51.1 aligned51.2 conversion
    (by decide) rfl rfl ⟨headerOK,generated,children⟩
#print axioms aligned51
#print axioms result51
end Joint104.Control.Full5At50
