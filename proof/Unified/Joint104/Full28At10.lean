import Unified.Joint104.RunPanel
import Unified.Joint104.RawPeak10
import Unified.Joint104.PositiveData26
import Unified.Joint104.ControlInput10
import Unified.Joint104.BasisBlock10
import Unified.Joint104.RunningPeak
import Unified.Joint104.Positive28Panel11
import Unified.Joint104.Positive28Panel12
import Unified.Joint104.Positive28Panel13
import Unified.Joint104.Positive28Panel14
import Unified.Joint104.Positive28Panel15

namespace Joint104.Control.Full28At10
open Literal Literal.ControlPack Literal.Nonzero.ControlPart28
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data26.param.low.length = 49 := by decide +kernel

theorem replay : checkProducts data26 base10 vector10 49 = true ∧
    configCharges data26 base10 vector10 49 cfg10 ∧
    (candidate data26 base10 vector10 49 0 == row11) = true ∧
    (candidate data26 base10 vector10 49 1 == row12) = true ∧
    (candidate data26 base10 vector10 49 2 == row13) = true ∧
    (candidate data26 base10 vector10 49 3 == row14) = true ∧
    (candidate data26 base10 vector10 49 4 == row15) = true := by
  unfold configCharges
  rw [parameterCharge_eq rawPeak10,runCharge,runMaximum]
  decide +kernel

theorem computed : Products 10 data26 base10 vector10 49 :=
  checkedProducts input10 basis10 replay.1

theorem result11 : PositivePanel box28 Local.inputs[26] data26 Leaves.box28 11 :=
  directPanel (l := Leaves.leaf46_10) (i := 0) (start := 10) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.1) replay.2.1 (by decide) rfl rfl verified11

theorem result12 : PositivePanel box28 Local.inputs[26] data26 Leaves.box28 12 :=
  directPanel (l := Leaves.leaf46_11) (i := 1) (start := 10) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.1) replay.2.1 (by decide) rfl rfl verified12

theorem result13 : PositivePanel box28 Local.inputs[26] data26 Leaves.box28 13 :=
  directPanel (l := Leaves.leaf46_12) (i := 2) (start := 10) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified13

theorem result14 : PositivePanel box28 Local.inputs[26] data26 Leaves.box28 14 :=
  directPanel (l := Leaves.leaf46_13) (i := 3) (start := 10) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified14

theorem result15 : PositivePanel box28 Local.inputs[26] data26 Leaves.box28 15 :=
  directPanel (l := Leaves.leaf46_14) (i := 4) (start := 10) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.2) replay.2.1 (by decide) rfl rfl verified15

theorem block (u : Nat) (h : 10 < u) (hu : u ≤ 15) : PositivePanel box28 Local.inputs[26] data26 Leaves.box28 u := by
  have e : u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 ∨ u = 15 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result11
  · exact result12
  · exact result13
  · exact result14
  · exact result15
#print axioms replay
#print axioms block
end Joint104.Control.Full28At10
