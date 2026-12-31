import Unified.Joint104.RunPanel
import Unified.Joint104.RawPeak30
import Unified.Joint104.PositiveData18
import Unified.Joint104.ControlInput30
import Unified.Joint104.BasisBlock30
import Unified.Joint104.RunningPeak
import Unified.Joint104.Positive20Panel31
import Unified.Joint104.Positive20Panel32
import Unified.Joint104.Positive20Panel33
import Unified.Joint104.Positive20Panel34
import Unified.Joint104.Positive20Panel35

namespace Joint104.Control.Full20At30
open Literal Literal.ControlPack Literal.Nonzero.ControlPart20
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data18.param.low.length = 72 := by decide +kernel

theorem replay : checkProducts data18 base30 vector30 72 = true ∧
    configCharges data18 base30 vector30 72 cfg30 ∧
    (candidate data18 base30 vector30 72 0 == row31) = true ∧
    (candidate data18 base30 vector30 72 1 == row32) = true ∧
    (candidate data18 base30 vector30 72 2 == row33) = true ∧
    (candidate data18 base30 vector30 72 3 == row34) = true ∧
    (candidate data18 base30 vector30 72 4 == row35) = true := by
  unfold configCharges
  rw [parameterCharge_eq rawPeak30,runCharge,runMaximum]
  decide +kernel

theorem computed : Products 30 data18 base30 vector30 72 :=
  checkedProducts input30 basis30 replay.1

theorem result31 : PositivePanel box20 Local.inputs[18] data18 Leaves.box20 31 :=
  directPanel (l := Leaves.leaf32_30) (i := 0) (start := 30) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.1) replay.2.1 (by decide) rfl rfl verified31

theorem result32 : PositivePanel box20 Local.inputs[18] data18 Leaves.box20 32 :=
  directPanel (l := Leaves.leaf32_31) (i := 1) (start := 30) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.1) replay.2.1 (by decide) rfl rfl verified32

theorem result33 : PositivePanel box20 Local.inputs[18] data18 Leaves.box20 33 :=
  directPanel (l := Leaves.leaf33_0) (i := 2) (start := 30) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified33

theorem result34 : PositivePanel box20 Local.inputs[18] data18 Leaves.box20 34 :=
  directPanel (l := Leaves.leaf33_1) (i := 3) (start := 30) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified34

theorem result35 : PositivePanel box20 Local.inputs[18] data18 Leaves.box20 35 :=
  directPanel (l := Leaves.leaf33_2) (i := 4) (start := 30) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.2) replay.2.1 (by decide) rfl rfl verified35

theorem block (u : Nat) (h : 30 < u) (hu : u ≤ 35) : PositivePanel box20 Local.inputs[18] data18 Leaves.box20 u := by
  have e : u = 31 ∨ u = 32 ∨ u = 33 ∨ u = 34 ∨ u = 35 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result31
  · exact result32
  · exact result33
  · exact result34
  · exact result35
#print axioms replay
#print axioms block
end Joint104.Control.Full20At30
