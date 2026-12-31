import Unified.Joint104.RunPanel
import Unified.Joint104.RawPeak50
import Unified.Joint104.PositiveData21
import Unified.Joint104.ControlInput50
import Unified.Joint104.BasisBlock50
import Unified.Joint104.RunningPeak
import Unified.Joint104.Positive23Panel51
import Unified.Joint104.Positive23Panel52
import Unified.Joint104.Positive23Panel53
import Unified.Joint104.Positive23Panel54
import Unified.Joint104.Positive23Panel55

namespace Joint104.Control.Full23At50
open Literal Literal.ControlPack Literal.Nonzero.ControlPart23
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data21.param.low.length = 56 := by decide +kernel

theorem replay : checkProducts data21 base50 vector50 56 = true ∧
    configCharges data21 base50 vector50 56 cfg50 ∧
    (candidate data21 base50 vector50 56 0 == row51) = true ∧
    (candidate data21 base50 vector50 56 1 == row52) = true ∧
    (candidate data21 base50 vector50 56 2 == row53) = true ∧
    (candidate data21 base50 vector50 56 3 == row54) = true ∧
    (candidate data21 base50 vector50 56 4 == row55) = true := by
  unfold configCharges
  rw [parameterCharge_eq rawPeak50,runCharge,runMaximum]
  decide +kernel

theorem computed : Products 50 data21 base50 vector50 56 :=
  checkedProducts input50 basis50 replay.1

theorem result51 : PositivePanel box23 Local.inputs[21] data21 Leaves.box23 51 :=
  directPanel (l := Leaves.leaf38_26) (i := 0) (start := 50) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.1) replay.2.1 (by decide) rfl rfl verified51

theorem result52 : PositivePanel box23 Local.inputs[21] data21 Leaves.box23 52 :=
  directPanel (l := Leaves.leaf38_27) (i := 1) (start := 50) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.1) replay.2.1 (by decide) rfl rfl verified52

theorem result53 : PositivePanel box23 Local.inputs[21] data21 Leaves.box23 53 :=
  directPanel (l := Leaves.leaf38_28) (i := 2) (start := 50) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified53

theorem result54 : PositivePanel box23 Local.inputs[21] data21 Leaves.box23 54 :=
  directPanel (l := Leaves.leaf38_29) (i := 3) (start := 50) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified54

theorem result55 : PositivePanel box23 Local.inputs[21] data21 Leaves.box23 55 :=
  directPanel (l := Leaves.leaf38_30) (i := 4) (start := 50) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.2) replay.2.1 (by decide) rfl rfl verified55

theorem block (u : Nat) (h : 50 < u) (hu : u ≤ 55) : PositivePanel box23 Local.inputs[21] data21 Leaves.box23 u := by
  have e : u = 51 ∨ u = 52 ∨ u = 53 ∨ u = 54 ∨ u = 55 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result51
  · exact result52
  · exact result53
  · exact result54
  · exact result55
#print axioms replay
#print axioms block
end Joint104.Control.Full23At50
