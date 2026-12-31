import Unified.Joint104.RunPanel
import Unified.Joint104.RawPeak10
import Unified.Joint104.PositiveData34
import Unified.Joint104.ControlInput10
import Unified.Joint104.BasisBlock10
import Unified.Joint104.RunningPeak
import Unified.Joint104.Positive36Panel11
import Unified.Joint104.Positive36Panel12
import Unified.Joint104.Positive36Panel13
import Unified.Joint104.Positive36Panel14
import Unified.Joint104.Positive36Panel15

namespace Joint104.Control.Full36At10
open Literal Literal.ControlPack Literal.Nonzero.ControlPart36
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data34.param.low.length = 36 := by decide +kernel

theorem replay : checkProducts data34 base10 vector10 36 = true ∧
    configCharges data34 base10 vector10 36 cfg10 ∧
    (candidate data34 base10 vector10 36 0 == row11) = true ∧
    (candidate data34 base10 vector10 36 1 == row12) = true ∧
    (candidate data34 base10 vector10 36 2 == row13) = true ∧
    (candidate data34 base10 vector10 36 3 == row14) = true ∧
    (candidate data34 base10 vector10 36 4 == row15) = true := by
  unfold configCharges
  rw [parameterCharge_eq rawPeak10,runCharge,runMaximum]
  decide +kernel

theorem computed : Products 10 data34 base10 vector10 36 :=
  checkedProducts input10 basis10 replay.1

theorem result11 : PositivePanel box36 Local.inputs[34] data34 Leaves.box36 11 :=
  directPanel (l := Leaves.leaf60_10) (i := 0) (start := 10) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.1) replay.2.1 (by decide) rfl rfl verified11

theorem result12 : PositivePanel box36 Local.inputs[34] data34 Leaves.box36 12 :=
  directPanel (l := Leaves.leaf60_11) (i := 1) (start := 10) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.1) replay.2.1 (by decide) rfl rfl verified12

theorem result13 : PositivePanel box36 Local.inputs[34] data34 Leaves.box36 13 :=
  directPanel (l := Leaves.leaf60_12) (i := 2) (start := 10) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified13

theorem result14 : PositivePanel box36 Local.inputs[34] data34 Leaves.box36 14 :=
  directPanel (l := Leaves.leaf60_13) (i := 3) (start := 10) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified14

theorem result15 : PositivePanel box36 Local.inputs[34] data34 Leaves.box36 15 :=
  directPanel (l := Leaves.leaf60_14) (i := 4) (start := 10) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.2) replay.2.1 (by decide) rfl rfl verified15

theorem block (u : Nat) (h : 10 < u) (hu : u ≤ 15) : PositivePanel box36 Local.inputs[34] data34 Leaves.box36 u := by
  have e : u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 ∨ u = 15 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result11
  · exact result12
  · exact result13
  · exact result14
  · exact result15
#print axioms replay
#print axioms block
end Joint104.Control.Full36At10
