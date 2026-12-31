import Unified.Joint104.RunPanel
import Unified.Joint104.RawPeak30
import Unified.Joint104.PositiveData20
import Unified.Joint104.ControlInput30
import Unified.Joint104.BasisBlock30
import Unified.Joint104.RunningPeak
import Unified.Joint104.Positive22Panel31
import Unified.Joint104.Positive22Panel32
import Unified.Joint104.Positive22Panel33
import Unified.Joint104.Positive22Panel34
import Unified.Joint104.Positive22Panel35

namespace Joint104.Control.Full22At30
open Literal Literal.ControlPack Literal.Nonzero.ControlPart22
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data20.param.low.length = 64 := by decide +kernel

theorem replay : checkProducts data20 base30 vector30 64 = true ∧
    configCharges data20 base30 vector30 64 cfg30 ∧
    (candidate data20 base30 vector30 64 0 == row31) = true ∧
    (candidate data20 base30 vector30 64 1 == row32) = true ∧
    (candidate data20 base30 vector30 64 2 == row33) = true ∧
    (candidate data20 base30 vector30 64 3 == row34) = true ∧
    (candidate data20 base30 vector30 64 4 == row35) = true := by
  unfold configCharges
  rw [parameterCharge_eq rawPeak30,runCharge,runMaximum]
  decide +kernel

theorem computed : Products 30 data20 base30 vector30 64 :=
  checkedProducts input30 basis30 replay.1

theorem result31 : PositivePanel box22 Local.inputs[20] data20 Leaves.box22 31 :=
  directPanel (l := Leaves.leaf36_14) (i := 0) (start := 30) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.1) replay.2.1 (by decide) rfl rfl verified31

theorem result32 : PositivePanel box22 Local.inputs[20] data20 Leaves.box22 32 :=
  directPanel (l := Leaves.leaf36_15) (i := 1) (start := 30) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.1) replay.2.1 (by decide) rfl rfl verified32

theorem result33 : PositivePanel box22 Local.inputs[20] data20 Leaves.box22 33 :=
  directPanel (l := Leaves.leaf36_16) (i := 2) (start := 30) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified33

theorem result34 : PositivePanel box22 Local.inputs[20] data20 Leaves.box22 34 :=
  directPanel (l := Leaves.leaf36_17) (i := 3) (start := 30) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified34

theorem result35 : PositivePanel box22 Local.inputs[20] data20 Leaves.box22 35 :=
  directPanel (l := Leaves.leaf36_18) (i := 4) (start := 30) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.2) replay.2.1 (by decide) rfl rfl verified35

theorem block (u : Nat) (h : 30 < u) (hu : u ≤ 35) : PositivePanel box22 Local.inputs[20] data20 Leaves.box22 u := by
  have e : u = 31 ∨ u = 32 ∨ u = 33 ∨ u = 34 ∨ u = 35 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result31
  · exact result32
  · exact result33
  · exact result34
  · exact result35
#print axioms replay
#print axioms block
end Joint104.Control.Full22At30
