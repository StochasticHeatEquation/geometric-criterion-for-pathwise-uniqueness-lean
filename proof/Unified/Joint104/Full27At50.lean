import Unified.Joint104.RunPanel
import Unified.Joint104.RawPeak50
import Unified.Joint104.PositiveData25
import Unified.Joint104.ControlInput50
import Unified.Joint104.BasisBlock50
import Unified.Joint104.RunningPeak
import Unified.Joint104.Positive27Panel51
import Unified.Joint104.Positive27Panel52
import Unified.Joint104.Positive27Panel53
import Unified.Joint104.Positive27Panel54
import Unified.Joint104.Positive27Panel55

namespace Joint104.Control.Full27At50
open Literal Literal.ControlPack Literal.Nonzero.ControlPart27
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data25.param.low.length = 49 := by decide +kernel

theorem replay : checkProducts data25 base50 vector50 49 = true ∧
    configCharges data25 base50 vector50 49 cfg50 ∧
    (candidate data25 base50 vector50 49 0 == row51) = true ∧
    (candidate data25 base50 vector50 49 1 == row52) = true ∧
    (candidate data25 base50 vector50 49 2 == row53) = true ∧
    (candidate data25 base50 vector50 49 3 == row54) = true ∧
    (candidate data25 base50 vector50 49 4 == row55) = true := by
  unfold configCharges
  rw [parameterCharge_eq rawPeak50,runCharge,runMaximum]
  decide +kernel

theorem computed : Products 50 data25 base50 vector50 49 :=
  checkedProducts input50 basis50 replay.1

theorem result51 : PositivePanel box27 Local.inputs[25] data25 Leaves.box27 51 :=
  directPanel (l := Leaves.leaf45_26) (i := 0) (start := 50) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.1) replay.2.1 (by decide) rfl rfl verified51

theorem result52 : PositivePanel box27 Local.inputs[25] data25 Leaves.box27 52 :=
  directPanel (l := Leaves.leaf45_27) (i := 1) (start := 50) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.1) replay.2.1 (by decide) rfl rfl verified52

theorem result53 : PositivePanel box27 Local.inputs[25] data25 Leaves.box27 53 :=
  directPanel (l := Leaves.leaf45_28) (i := 2) (start := 50) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified53

theorem result54 : PositivePanel box27 Local.inputs[25] data25 Leaves.box27 54 :=
  directPanel (l := Leaves.leaf45_29) (i := 3) (start := 50) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified54

theorem result55 : PositivePanel box27 Local.inputs[25] data25 Leaves.box27 55 :=
  directPanel (l := Leaves.leaf45_30) (i := 4) (start := 50) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.2) replay.2.1 (by decide) rfl rfl verified55

theorem block (u : Nat) (h : 50 < u) (hu : u ≤ 55) : PositivePanel box27 Local.inputs[25] data25 Leaves.box27 u := by
  have e : u = 51 ∨ u = 52 ∨ u = 53 ∨ u = 54 ∨ u = 55 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result51
  · exact result52
  · exact result53
  · exact result54
  · exact result55
#print axioms replay
#print axioms block
end Joint104.Control.Full27At50
