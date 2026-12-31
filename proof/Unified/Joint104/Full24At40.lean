import Unified.Joint104.RunPanel
import Unified.Joint104.RawPeak40
import Unified.Joint104.PositiveData22
import Unified.Joint104.ControlInput40
import Unified.Joint104.BasisBlock40
import Unified.Joint104.RunningPeak
import Unified.Joint104.Positive24Panel41
import Unified.Joint104.Positive24Panel42
import Unified.Joint104.Positive24Panel43
import Unified.Joint104.Positive24Panel44
import Unified.Joint104.Positive24Panel45

namespace Joint104.Control.Full24At40
open Literal Literal.ControlPack Literal.Nonzero.ControlPart24
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data22.param.low.length = 48 := by decide +kernel

theorem replay : checkProducts data22 base40 vector40 48 = true ∧
    configCharges data22 base40 vector40 48 cfg40 ∧
    (candidate data22 base40 vector40 48 0 == row41) = true ∧
    (candidate data22 base40 vector40 48 1 == row42) = true ∧
    (candidate data22 base40 vector40 48 2 == row43) = true ∧
    (candidate data22 base40 vector40 48 3 == row44) = true ∧
    (candidate data22 base40 vector40 48 4 == row45) = true := by
  unfold configCharges
  rw [parameterCharge_eq rawPeak40,runCharge,runMaximum]
  decide +kernel

theorem computed : Products 40 data22 base40 vector40 48 :=
  checkedProducts input40 basis40 replay.1

theorem result41 : PositivePanel box24 Local.inputs[22] data22 Leaves.box24 41 :=
  directPanel (l := Leaves.leaf40_8) (i := 0) (start := 40) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.1) replay.2.1 (by decide) rfl rfl verified41

theorem result42 : PositivePanel box24 Local.inputs[22] data22 Leaves.box24 42 :=
  directPanel (l := Leaves.leaf40_9) (i := 1) (start := 40) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.1) replay.2.1 (by decide) rfl rfl verified42

theorem result43 : PositivePanel box24 Local.inputs[22] data22 Leaves.box24 43 :=
  directPanel (l := Leaves.leaf40_10) (i := 2) (start := 40) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified43

theorem result44 : PositivePanel box24 Local.inputs[22] data22 Leaves.box24 44 :=
  directPanel (l := Leaves.leaf40_11) (i := 3) (start := 40) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified44

theorem result45 : PositivePanel box24 Local.inputs[22] data22 Leaves.box24 45 :=
  directPanel (l := Leaves.leaf40_12) (i := 4) (start := 40) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.2) replay.2.1 (by decide) rfl rfl verified45

theorem block (u : Nat) (h : 40 < u) (hu : u ≤ 45) : PositivePanel box24 Local.inputs[22] data22 Leaves.box24 u := by
  have e : u = 41 ∨ u = 42 ∨ u = 43 ∨ u = 44 ∨ u = 45 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result41
  · exact result42
  · exact result43
  · exact result44
  · exact result45
#print axioms replay
#print axioms block
end Joint104.Control.Full24At40
