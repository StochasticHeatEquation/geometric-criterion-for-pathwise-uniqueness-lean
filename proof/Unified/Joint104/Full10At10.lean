import Unified.Joint104.RunPanel
import Unified.Joint104.RawPeak10
import Unified.Joint104.PositiveData08
import Unified.Joint104.ControlInput10
import Unified.Joint104.BasisBlock10
import Unified.Joint104.RunningPeak
import Unified.Joint104.Positive10Panel11
import Unified.Joint104.Positive10Panel12
import Unified.Joint104.Positive10Panel13
import Unified.Joint104.Positive10Panel14
import Unified.Joint104.Positive10Panel15

namespace Joint104.Control.Full10At10
open Literal Literal.ControlPack Literal.Nonzero.ControlPart10
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data8.param.low.length = 100 := by decide +kernel

theorem replay : checkProducts data8 base10 vector10 100 = true ∧
    configCharges data8 base10 vector10 100 cfg10 ∧
    (candidate data8 base10 vector10 100 0 == row11) = true ∧
    (candidate data8 base10 vector10 100 1 == row12) = true ∧
    (candidate data8 base10 vector10 100 2 == row13) = true ∧
    (candidate data8 base10 vector10 100 3 == row14) = true ∧
    (candidate data8 base10 vector10 100 4 == row15) = true := by
  unfold configCharges
  rw [parameterCharge_eq rawPeak10,runCharge,runMaximum]
  decide +kernel

theorem computed : Products 10 data8 base10 vector10 100 :=
  checkedProducts input10 basis10 replay.1

theorem result11 : PositivePanel box10 Local.inputs[8] data8 Leaves.box10 11 :=
  directPanel (l := Leaves.leaf14_17) (i := 0) (start := 10) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.1) replay.2.1 (by decide) rfl rfl verified11

theorem result12 : PositivePanel box10 Local.inputs[8] data8 Leaves.box10 12 :=
  directPanel (l := Leaves.leaf14_18) (i := 1) (start := 10) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.1) replay.2.1 (by decide) rfl rfl verified12

theorem result13 : PositivePanel box10 Local.inputs[8] data8 Leaves.box10 13 :=
  directPanel (l := Leaves.leaf14_19) (i := 2) (start := 10) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified13

theorem result14 : PositivePanel box10 Local.inputs[8] data8 Leaves.box10 14 :=
  directPanel (l := Leaves.leaf14_20) (i := 3) (start := 10) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified14

theorem result15 : PositivePanel box10 Local.inputs[8] data8 Leaves.box10 15 :=
  directPanel (l := Leaves.leaf14_21) (i := 4) (start := 10) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.2) replay.2.1 (by decide) rfl rfl verified15

theorem block (u : Nat) (h : 10 < u) (hu : u ≤ 15) : PositivePanel box10 Local.inputs[8] data8 Leaves.box10 u := by
  have e : u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 ∨ u = 15 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result11
  · exact result12
  · exact result13
  · exact result14
  · exact result15
#print axioms replay
#print axioms block
end Joint104.Control.Full10At10
