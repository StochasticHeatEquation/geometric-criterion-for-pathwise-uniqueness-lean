import Unified.Joint104.RunPanel
import Unified.Joint104.RawPeak5
import Unified.Joint104.PositiveData32
import Unified.Joint104.ControlInput5
import Unified.Joint104.BasisBlock5
import Unified.Joint104.RunningPeak
import Unified.Joint104.Positive34Panel6
import Unified.Joint104.Positive34Panel7
import Unified.Joint104.Positive34Panel8
import Unified.Joint104.Positive34Panel9
import Unified.Joint104.Positive34Panel10

namespace Joint104.Control.Full34At5
open Literal Literal.ControlPack Literal.Nonzero.ControlPart34
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data32.param.low.length = 42 := by decide +kernel

theorem replay : checkProducts data32 base5 vector5 42 = true ∧
    configCharges data32 base5 vector5 42 cfg5 ∧
    (candidate data32 base5 vector5 42 0 == row6) = true ∧
    (candidate data32 base5 vector5 42 1 == row7) = true ∧
    (candidate data32 base5 vector5 42 2 == row8) = true ∧
    (candidate data32 base5 vector5 42 3 == row9) = true ∧
    (candidate data32 base5 vector5 42 4 == row10) = true := by
  unfold configCharges
  rw [parameterCharge_eq rawPeak5,runCharge,runMaximum]
  decide +kernel

theorem computed : Products 5 data32 base5 vector5 42 :=
  checkedProducts input5 basis5 replay.1

theorem result6 : PositivePanel box34 Local.inputs[32] data32 Leaves.box34 6 :=
  directPanel (l := Leaves.leaf56_21) (i := 0) (start := 5) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.1) replay.2.1 (by decide) rfl rfl verified6

theorem result7 : PositivePanel box34 Local.inputs[32] data32 Leaves.box34 7 :=
  directPanel (l := Leaves.leaf56_22) (i := 1) (start := 5) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.1) replay.2.1 (by decide) rfl rfl verified7

theorem result8 : PositivePanel box34 Local.inputs[32] data32 Leaves.box34 8 :=
  directPanel (l := Leaves.leaf56_23) (i := 2) (start := 5) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified8

theorem result9 : PositivePanel box34 Local.inputs[32] data32 Leaves.box34 9 :=
  directPanel (l := Leaves.leaf56_24) (i := 3) (start := 5) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified9

theorem result10 : PositivePanel box34 Local.inputs[32] data32 Leaves.box34 10 :=
  directPanel (l := Leaves.leaf56_25) (i := 4) (start := 5) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.2) replay.2.1 (by decide) rfl rfl verified10

theorem block (u : Nat) (h : 5 < u) (hu : u ≤ 10) : PositivePanel box34 Local.inputs[32] data32 Leaves.box34 u := by
  have e : u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 ∨ u = 10 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result6
  · exact result7
  · exact result8
  · exact result9
  · exact result10
#print axioms replay
#print axioms block
end Joint104.Control.Full34At5
