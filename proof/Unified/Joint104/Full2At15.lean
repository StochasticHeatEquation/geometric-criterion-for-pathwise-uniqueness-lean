import Unified.Joint104.RunPanel
import Unified.Joint104.RawPeak15
import Unified.Joint104.PositiveData01
import Unified.Joint104.ControlInput15
import Unified.Joint104.BasisBlock15
import Unified.Joint104.RunningPeak
import Unified.Joint104.Positive2Panel16
import Unified.Joint104.Positive2Panel17
import Unified.Joint104.Positive2Panel18
import Unified.Joint104.Positive2Panel19
import Unified.Joint104.Positive2Panel20

namespace Joint104.Control.Full2At15
open Literal Literal.ControlPack Literal.Nonzero.ControlPart2
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data1.param.low.length = 42 := by decide +kernel

theorem replay : checkProducts data1 base15 vector15 42 = true ∧
    configCharges data1 base15 vector15 42 cfg15 ∧
    (candidate data1 base15 vector15 42 0 == row16) = true ∧
    (candidate data1 base15 vector15 42 1 == row17) = true ∧
    (candidate data1 base15 vector15 42 2 == row18) = true ∧
    (candidate data1 base15 vector15 42 3 == row19) = true ∧
    (candidate data1 base15 vector15 42 4 == row20) = true := by
  unfold configCharges
  rw [parameterCharge_eq rawPeak15,runCharge,runMaximum]
  decide +kernel

theorem computed : Products 15 data1 base15 vector15 42 :=
  checkedProducts input15 basis15 replay.1

theorem result16 : PositivePanel box2 Local.inputs[1] data1 Leaves.box02 16 :=
  directPanel (l := Leaves.leaf2_8) (i := 0) (start := 15) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.1) replay.2.1 (by decide) rfl rfl verified16

theorem result17 : PositivePanel box2 Local.inputs[1] data1 Leaves.box02 17 :=
  directPanel (l := Leaves.leaf2_9) (i := 1) (start := 15) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.1) replay.2.1 (by decide) rfl rfl verified17

theorem result18 : PositivePanel box2 Local.inputs[1] data1 Leaves.box02 18 :=
  directPanel (l := Leaves.leaf2_10) (i := 2) (start := 15) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified18

theorem result19 : PositivePanel box2 Local.inputs[1] data1 Leaves.box02 19 :=
  directPanel (l := Leaves.leaf2_11) (i := 3) (start := 15) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified19

theorem result20 : PositivePanel box2 Local.inputs[1] data1 Leaves.box02 20 :=
  directPanel (l := Leaves.leaf2_12) (i := 4) (start := 15) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.2) replay.2.1 (by decide) rfl rfl verified20

theorem block (u : Nat) (h : 15 < u) (hu : u ≤ 20) : PositivePanel box2 Local.inputs[1] data1 Leaves.box02 u := by
  have e : u = 16 ∨ u = 17 ∨ u = 18 ∨ u = 19 ∨ u = 20 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result16
  · exact result17
  · exact result18
  · exact result19
  · exact result20
#print axioms replay
#print axioms block
end Joint104.Control.Full2At15
