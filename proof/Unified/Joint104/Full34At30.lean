import Unified.Joint104.RunPanel
import Unified.Joint104.RawPeak30
import Unified.Joint104.PositiveData32
import Unified.Joint104.ControlInput30
import Unified.Joint104.BasisBlock30
import Unified.Joint104.RunningPeak
import Unified.Joint104.Positive34Panel31
import Unified.Joint104.Positive34Panel32
import Unified.Joint104.Positive34Panel33
import Unified.Joint104.Positive34Panel34
import Unified.Joint104.Positive34Panel35

namespace Joint104.Control.Full34At30
open Literal Literal.ControlPack Literal.Nonzero.ControlPart34
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data32.param.low.length = 42 := by decide +kernel

theorem replay : checkProducts data32 base30 vector30 42 = true ∧
    configCharges data32 base30 vector30 42 cfg30 ∧
    (candidate data32 base30 vector30 42 0 == row31) = true ∧
    (candidate data32 base30 vector30 42 1 == row32) = true ∧
    (candidate data32 base30 vector30 42 2 == row33) = true ∧
    (candidate data32 base30 vector30 42 3 == row34) = true ∧
    (candidate data32 base30 vector30 42 4 == row35) = true := by
  unfold configCharges
  rw [parameterCharge_eq rawPeak30,runCharge,runMaximum]
  decide +kernel

theorem computed : Products 30 data32 base30 vector30 42 :=
  checkedProducts input30 basis30 replay.1

theorem result31 : PositivePanel box34 Local.inputs[32] data32 Leaves.box34 31 :=
  directPanel (l := Leaves.leaf57_14) (i := 0) (start := 30) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.1) replay.2.1 (by decide) rfl rfl verified31

theorem result32 : PositivePanel box34 Local.inputs[32] data32 Leaves.box34 32 :=
  directPanel (l := Leaves.leaf57_15) (i := 1) (start := 30) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.1) replay.2.1 (by decide) rfl rfl verified32

theorem result33 : PositivePanel box34 Local.inputs[32] data32 Leaves.box34 33 :=
  directPanel (l := Leaves.leaf57_16) (i := 2) (start := 30) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified33

theorem result34 : PositivePanel box34 Local.inputs[32] data32 Leaves.box34 34 :=
  directPanel (l := Leaves.leaf57_17) (i := 3) (start := 30) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified34

theorem result35 : PositivePanel box34 Local.inputs[32] data32 Leaves.box34 35 :=
  directPanel (l := Leaves.leaf57_18) (i := 4) (start := 30) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.2) replay.2.1 (by decide) rfl rfl verified35

theorem block (u : Nat) (h : 30 < u) (hu : u ≤ 35) : PositivePanel box34 Local.inputs[32] data32 Leaves.box34 u := by
  have e : u = 31 ∨ u = 32 ∨ u = 33 ∨ u = 34 ∨ u = 35 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result31
  · exact result32
  · exact result33
  · exact result34
  · exact result35
#print axioms replay
#print axioms block
end Joint104.Control.Full34At30
