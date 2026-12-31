import Unified.Joint104.RunPanel
import Unified.Joint104.RawPeak40
import Unified.Joint104.PositiveData13
import Unified.Joint104.ControlInput40
import Unified.Joint104.BasisBlock40
import Unified.Joint104.RunningPeak
import Unified.Joint104.Positive15Panel41
import Unified.Joint104.Positive15Panel42
import Unified.Joint104.Positive15Panel43
import Unified.Joint104.Positive15Panel44
import Unified.Joint104.Positive15Panel45

namespace Joint104.Control.Full15At40
open Literal Literal.ControlPack Literal.Nonzero.ControlPart15
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data13.param.low.length = 35 := by decide +kernel

theorem replay : checkProducts data13 base40 vector40 35 = true ∧
    configCharges data13 base40 vector40 35 cfg40 ∧
    (candidate data13 base40 vector40 35 0 == row41) = true ∧
    (candidate data13 base40 vector40 35 1 == row42) = true ∧
    (candidate data13 base40 vector40 35 2 == row43) = true ∧
    (candidate data13 base40 vector40 35 3 == row44) = true ∧
    (candidate data13 base40 vector40 35 4 == row45) = true := by
  unfold configCharges
  rw [parameterCharge_eq rawPeak40,runCharge,runMaximum]
  decide +kernel

theorem computed : Products 40 data13 base40 vector40 35 :=
  checkedProducts input40 basis40 replay.1

theorem result41 : PositivePanel box15 Local.inputs[13] data13 Leaves.box15 41 :=
  directPanel (l := Leaves.leaf24_7) (i := 0) (start := 40) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.1) replay.2.1 (by decide) rfl rfl verified41

theorem result42 : PositivePanel box15 Local.inputs[13] data13 Leaves.box15 42 :=
  directPanel (l := Leaves.leaf24_8) (i := 1) (start := 40) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.1) replay.2.1 (by decide) rfl rfl verified42

theorem result43 : PositivePanel box15 Local.inputs[13] data13 Leaves.box15 43 :=
  directPanel (l := Leaves.leaf24_9) (i := 2) (start := 40) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified43

theorem result44 : PositivePanel box15 Local.inputs[13] data13 Leaves.box15 44 :=
  directPanel (l := Leaves.leaf24_10) (i := 3) (start := 40) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified44

theorem result45 : PositivePanel box15 Local.inputs[13] data13 Leaves.box15 45 :=
  directPanel (l := Leaves.leaf24_11) (i := 4) (start := 40) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.2) replay.2.1 (by decide) rfl rfl verified45

theorem block (u : Nat) (h : 40 < u) (hu : u ≤ 45) : PositivePanel box15 Local.inputs[13] data13 Leaves.box15 u := by
  have e : u = 41 ∨ u = 42 ∨ u = 43 ∨ u = 44 ∨ u = 45 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result41
  · exact result42
  · exact result43
  · exact result44
  · exact result45
#print axioms replay
#print axioms block
end Joint104.Control.Full15At40
