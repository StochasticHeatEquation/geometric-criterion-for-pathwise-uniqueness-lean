import Unified.Joint104.RunPanel
import Unified.Joint104.RawPeak20
import Unified.Joint104.PositiveData32
import Unified.Joint104.ControlInput20
import Unified.Joint104.BasisBlock20
import Unified.Joint104.RunningPeak
import Unified.Joint104.Positive34Panel21
import Unified.Joint104.Positive34Panel22
import Unified.Joint104.Positive34Panel23
import Unified.Joint104.Positive34Panel24
import Unified.Joint104.Positive34Panel25

namespace Joint104.Control.Full34At20
open Literal Literal.ControlPack Literal.Nonzero.ControlPart34
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data32.param.low.length = 42 := by decide +kernel

theorem replay : checkProducts data32 base20 vector20 42 = true ∧
    configCharges data32 base20 vector20 42 cfg20 ∧
    (candidate data32 base20 vector20 42 0 == row21) = true ∧
    (candidate data32 base20 vector20 42 1 == row22) = true ∧
    (candidate data32 base20 vector20 42 2 == row23) = true ∧
    (candidate data32 base20 vector20 42 3 == row24) = true ∧
    (candidate data32 base20 vector20 42 4 == row25) = true := by
  unfold configCharges
  rw [parameterCharge_eq rawPeak20,runCharge,runMaximum]
  decide +kernel

theorem computed : Products 20 data32 base20 vector20 42 :=
  checkedProducts input20 basis20 replay.1

theorem result21 : PositivePanel box34 Local.inputs[32] data32 Leaves.box34 21 :=
  directPanel (l := Leaves.leaf57_4) (i := 0) (start := 20) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.1) replay.2.1 (by decide) rfl rfl verified21

theorem result22 : PositivePanel box34 Local.inputs[32] data32 Leaves.box34 22 :=
  directPanel (l := Leaves.leaf57_5) (i := 1) (start := 20) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.1) replay.2.1 (by decide) rfl rfl verified22

theorem result23 : PositivePanel box34 Local.inputs[32] data32 Leaves.box34 23 :=
  directPanel (l := Leaves.leaf57_6) (i := 2) (start := 20) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified23

theorem result24 : PositivePanel box34 Local.inputs[32] data32 Leaves.box34 24 :=
  directPanel (l := Leaves.leaf57_7) (i := 3) (start := 20) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified24

theorem result25 : PositivePanel box34 Local.inputs[32] data32 Leaves.box34 25 :=
  directPanel (l := Leaves.leaf57_8) (i := 4) (start := 20) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.2) replay.2.1 (by decide) rfl rfl verified25

theorem block (u : Nat) (h : 20 < u) (hu : u ≤ 25) : PositivePanel box34 Local.inputs[32] data32 Leaves.box34 u := by
  have e : u = 21 ∨ u = 22 ∨ u = 23 ∨ u = 24 ∨ u = 25 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result21
  · exact result22
  · exact result23
  · exact result24
  · exact result25
#print axioms replay
#print axioms block
end Joint104.Control.Full34At20
