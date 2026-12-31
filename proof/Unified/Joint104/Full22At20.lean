import Unified.Joint104.RunPanel
import Unified.Joint104.RawPeak20
import Unified.Joint104.PositiveData20
import Unified.Joint104.ControlInput20
import Unified.Joint104.BasisBlock20
import Unified.Joint104.RunningPeak
import Unified.Joint104.Positive22Panel21
import Unified.Joint104.Positive22Panel22
import Unified.Joint104.Positive22Panel23
import Unified.Joint104.Positive22Panel24
import Unified.Joint104.Positive22Panel25

namespace Joint104.Control.Full22At20
open Literal Literal.ControlPack Literal.Nonzero.ControlPart22
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data20.param.low.length = 64 := by decide +kernel

theorem replay : checkProducts data20 base20 vector20 64 = true ∧
    configCharges data20 base20 vector20 64 cfg20 ∧
    (candidate data20 base20 vector20 64 0 == row21) = true ∧
    (candidate data20 base20 vector20 64 1 == row22) = true ∧
    (candidate data20 base20 vector20 64 2 == row23) = true ∧
    (candidate data20 base20 vector20 64 3 == row24) = true ∧
    (candidate data20 base20 vector20 64 4 == row25) = true := by
  unfold configCharges
  rw [parameterCharge_eq rawPeak20,runCharge,runMaximum]
  decide +kernel

theorem computed : Products 20 data20 base20 vector20 64 :=
  checkedProducts input20 basis20 replay.1

theorem result21 : PositivePanel box22 Local.inputs[20] data20 Leaves.box22 21 :=
  directPanel (l := Leaves.leaf36_4) (i := 0) (start := 20) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.1) replay.2.1 (by decide) rfl rfl verified21

theorem result22 : PositivePanel box22 Local.inputs[20] data20 Leaves.box22 22 :=
  directPanel (l := Leaves.leaf36_5) (i := 1) (start := 20) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.1) replay.2.1 (by decide) rfl rfl verified22

theorem result23 : PositivePanel box22 Local.inputs[20] data20 Leaves.box22 23 :=
  directPanel (l := Leaves.leaf36_6) (i := 2) (start := 20) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified23

theorem result24 : PositivePanel box22 Local.inputs[20] data20 Leaves.box22 24 :=
  directPanel (l := Leaves.leaf36_7) (i := 3) (start := 20) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified24

theorem result25 : PositivePanel box22 Local.inputs[20] data20 Leaves.box22 25 :=
  directPanel (l := Leaves.leaf36_8) (i := 4) (start := 20) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.2) replay.2.1 (by decide) rfl rfl verified25

theorem block (u : Nat) (h : 20 < u) (hu : u ≤ 25) : PositivePanel box22 Local.inputs[20] data20 Leaves.box22 u := by
  have e : u = 21 ∨ u = 22 ∨ u = 23 ∨ u = 24 ∨ u = 25 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result21
  · exact result22
  · exact result23
  · exact result24
  · exact result25
#print axioms replay
#print axioms block
end Joint104.Control.Full22At20
