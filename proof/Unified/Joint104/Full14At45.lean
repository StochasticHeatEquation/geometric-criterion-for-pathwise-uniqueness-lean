import Unified.Joint104.RunPanel
import Unified.Joint104.RawPeak45
import Unified.Joint104.PositiveData12
import Unified.Joint104.ControlInput45
import Unified.Joint104.BasisBlock45
import Unified.Joint104.RunningPeak
import Unified.Joint104.Positive14Panel46
import Unified.Joint104.Positive14Panel47
import Unified.Joint104.Positive14Panel48
import Unified.Joint104.Positive14Panel49
import Unified.Joint104.Positive14Panel50

namespace Joint104.Control.Full14At45
open Literal Literal.ControlPack Literal.Nonzero.ControlPart14
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data12.param.low.length = 64 := by decide +kernel

theorem replay : checkProducts data12 base45 vector45 64 = true ∧
    configCharges data12 base45 vector45 64 cfg45 ∧
    (candidate data12 base45 vector45 64 0 == row46) = true ∧
    (candidate data12 base45 vector45 64 1 == row47) = true ∧
    (candidate data12 base45 vector45 64 2 == row48) = true ∧
    (candidate data12 base45 vector45 64 3 == row49) = true ∧
    (candidate data12 base45 vector45 64 4 == row50) = true := by
  unfold configCharges
  rw [parameterCharge_eq rawPeak45,runCharge,runMaximum]
  decide +kernel

theorem computed : Products 45 data12 base45 vector45 64 :=
  checkedProducts input45 basis45 replay.1

theorem result46 : PositivePanel box14 Local.inputs[12] data12 Leaves.box14 46 :=
  directPanel (l := Leaves.leaf22_20) (i := 0) (start := 45) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.1) replay.2.1 (by decide) rfl rfl verified46

theorem result47 : PositivePanel box14 Local.inputs[12] data12 Leaves.box14 47 :=
  directPanel (l := Leaves.leaf22_21) (i := 1) (start := 45) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.1) replay.2.1 (by decide) rfl rfl verified47

theorem result48 : PositivePanel box14 Local.inputs[12] data12 Leaves.box14 48 :=
  directPanel (l := Leaves.leaf22_22) (i := 2) (start := 45) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified48

theorem result49 : PositivePanel box14 Local.inputs[12] data12 Leaves.box14 49 :=
  directPanel (l := Leaves.leaf22_23) (i := 3) (start := 45) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified49

theorem result50 : PositivePanel box14 Local.inputs[12] data12 Leaves.box14 50 :=
  directPanel (l := Leaves.leaf22_24) (i := 4) (start := 45) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.2) replay.2.1 (by decide) rfl rfl verified50

theorem block (u : Nat) (h : 45 < u) (hu : u ≤ 50) : PositivePanel box14 Local.inputs[12] data12 Leaves.box14 u := by
  have e : u = 46 ∨ u = 47 ∨ u = 48 ∨ u = 49 ∨ u = 50 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result46
  · exact result47
  · exact result48
  · exact result49
  · exact result50
#print axioms replay
#print axioms block
end Joint104.Control.Full14At45
