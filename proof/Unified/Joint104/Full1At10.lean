import Unified.Joint104.RunPanel
import Unified.Joint104.RawPeak10
import Unified.Joint104.PositiveData00
import Unified.Joint104.ControlInput10
import Unified.Joint104.BasisBlock10
import Unified.Joint104.RunningPeak
import Unified.Joint104.Positive1Panel11
import Unified.Joint104.Positive1Panel12
import Unified.Joint104.Positive1Panel13
import Unified.Joint104.Positive1Panel14
import Unified.Joint104.Positive1Panel15

namespace Joint104.Control.Full1At10
open Literal Literal.ControlPack Literal.Nonzero.ControlPart1
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data0.param.low.length = 42 := by decide +kernel

theorem replay : checkProducts data0 base10 vector10 42 = true ∧
    configCharges data0 base10 vector10 42 cfg10 ∧
    (candidate data0 base10 vector10 42 0 == row11) = true ∧
    (candidate data0 base10 vector10 42 1 == row12) = true ∧
    (candidate data0 base10 vector10 42 2 == row13) = true ∧
    (candidate data0 base10 vector10 42 3 == row14) = true ∧
    (candidate data0 base10 vector10 42 4 == row15) = true := by
  unfold configCharges
  rw [parameterCharge_eq rawPeak10,runCharge,runMaximum]
  decide +kernel

theorem computed : Products 10 data0 base10 vector10 42 :=
  checkedProducts input10 basis10 replay.1

theorem result11 : PositivePanel box1 Local.inputs[0] data0 Leaves.box01 11 :=
  directPanel (l := Leaves.leaf0_11) (i := 0) (start := 10) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.1) replay.2.1 (by decide) rfl rfl verified11

theorem result12 : PositivePanel box1 Local.inputs[0] data0 Leaves.box01 12 :=
  directPanel (l := Leaves.leaf0_12) (i := 1) (start := 10) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.1) replay.2.1 (by decide) rfl rfl verified12

theorem result13 : PositivePanel box1 Local.inputs[0] data0 Leaves.box01 13 :=
  directPanel (l := Leaves.leaf0_13) (i := 2) (start := 10) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified13

theorem result14 : PositivePanel box1 Local.inputs[0] data0 Leaves.box01 14 :=
  directPanel (l := Leaves.leaf0_14) (i := 3) (start := 10) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified14

theorem result15 : PositivePanel box1 Local.inputs[0] data0 Leaves.box01 15 :=
  directPanel (l := Leaves.leaf0_15) (i := 4) (start := 10) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.2) replay.2.1 (by decide) rfl rfl verified15

theorem block (u : Nat) (h : 10 < u) (hu : u ≤ 15) : PositivePanel box1 Local.inputs[0] data0 Leaves.box01 u := by
  have e : u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 ∨ u = 15 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result11
  · exact result12
  · exact result13
  · exact result14
  · exact result15
#print axioms replay
#print axioms block
end Joint104.Control.Full1At10
