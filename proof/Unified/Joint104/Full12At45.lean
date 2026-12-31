import Unified.Joint104.RunPanel
import Unified.Joint104.RawPeak45
import Unified.Joint104.PositiveData10
import Unified.Joint104.ControlInput45
import Unified.Joint104.BasisBlock45
import Unified.Joint104.RunningPeak
import Unified.Joint104.Positive12Panel46
import Unified.Joint104.Positive12Panel47
import Unified.Joint104.Positive12Panel48
import Unified.Joint104.Positive12Panel49
import Unified.Joint104.Positive12Panel50

namespace Joint104.Control.Full12At45
open Literal Literal.ControlPack Literal.Nonzero.ControlPart12
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data10.param.low.length = 90 := by decide +kernel

theorem replay : checkProducts data10 base45 vector45 90 = true ∧
    configCharges data10 base45 vector45 90 cfg45 ∧
    (candidate data10 base45 vector45 90 0 == row46) = true ∧
    (candidate data10 base45 vector45 90 1 == row47) = true ∧
    (candidate data10 base45 vector45 90 2 == row48) = true ∧
    (candidate data10 base45 vector45 90 3 == row49) = true ∧
    (candidate data10 base45 vector45 90 4 == row50) = true := by
  unfold configCharges
  rw [parameterCharge_eq rawPeak45,runCharge,runMaximum]
  decide +kernel

theorem computed : Products 45 data10 base45 vector45 90 :=
  checkedProducts input45 basis45 replay.1

theorem result46 : PositivePanel box12 Local.inputs[10] data10 Leaves.box12 46 :=
  directPanel (l := Leaves.leaf19_4) (i := 0) (start := 45) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.1) replay.2.1 (by decide) rfl rfl verified46

theorem result47 : PositivePanel box12 Local.inputs[10] data10 Leaves.box12 47 :=
  directPanel (l := Leaves.leaf19_5) (i := 1) (start := 45) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.1) replay.2.1 (by decide) rfl rfl verified47

theorem result48 : PositivePanel box12 Local.inputs[10] data10 Leaves.box12 48 :=
  directPanel (l := Leaves.leaf19_6) (i := 2) (start := 45) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified48

theorem result49 : PositivePanel box12 Local.inputs[10] data10 Leaves.box12 49 :=
  directPanel (l := Leaves.leaf19_7) (i := 3) (start := 45) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified49

theorem result50 : PositivePanel box12 Local.inputs[10] data10 Leaves.box12 50 :=
  directPanel (l := Leaves.leaf19_8) (i := 4) (start := 45) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.2) replay.2.1 (by decide) rfl rfl verified50

theorem block (u : Nat) (h : 45 < u) (hu : u ≤ 50) : PositivePanel box12 Local.inputs[10] data10 Leaves.box12 u := by
  have e : u = 46 ∨ u = 47 ∨ u = 48 ∨ u = 49 ∨ u = 50 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result46
  · exact result47
  · exact result48
  · exact result49
  · exact result50
#print axioms replay
#print axioms block
end Joint104.Control.Full12At45
