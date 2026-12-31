import Unified.Joint104.RunPanel
import Unified.Joint104.RawPeak30
import Unified.Joint104.PositiveData07
import Unified.Joint104.ControlInput30
import Unified.Joint104.BasisBlock30
import Unified.Joint104.RunningPeak
import Unified.Joint104.Positive8Panel31
import Unified.Joint104.Positive8Panel32
import Unified.Joint104.Positive8Panel33
import Unified.Joint104.Positive8Panel34
import Unified.Joint104.Positive8Panel35

namespace Joint104.Control.Full8At30
open Literal Literal.ControlPack Literal.Nonzero.ControlPart8
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data7.param.low.length = 64 := by decide +kernel

theorem replay : checkProducts data7 base30 vector30 64 = true ∧
    configCharges data7 base30 vector30 64 cfg30 ∧
    (candidate data7 base30 vector30 64 0 == row31) = true ∧
    (candidate data7 base30 vector30 64 1 == row32) = true ∧
    (candidate data7 base30 vector30 64 2 == row33) = true ∧
    (candidate data7 base30 vector30 64 3 == row34) = true ∧
    (candidate data7 base30 vector30 64 4 == row35) = true := by
  unfold configCharges
  rw [parameterCharge_eq rawPeak30,runCharge,runMaximum]
  decide +kernel

theorem computed : Products 30 data7 base30 vector30 64 :=
  checkedProducts input30 basis30 replay.1

theorem result31 : PositivePanel box8 Local.inputs[7] data7 Leaves.box08 31 :=
  directPanel (l := Leaves.leaf13_13) (i := 0) (start := 30) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.1) replay.2.1 (by decide) rfl rfl verified31

theorem result32 : PositivePanel box8 Local.inputs[7] data7 Leaves.box08 32 :=
  directPanel (l := Leaves.leaf13_14) (i := 1) (start := 30) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.1) replay.2.1 (by decide) rfl rfl verified32

theorem result33 : PositivePanel box8 Local.inputs[7] data7 Leaves.box08 33 :=
  directPanel (l := Leaves.leaf13_15) (i := 2) (start := 30) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified33

theorem result34 : PositivePanel box8 Local.inputs[7] data7 Leaves.box08 34 :=
  directPanel (l := Leaves.leaf13_16) (i := 3) (start := 30) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified34

theorem result35 : PositivePanel box8 Local.inputs[7] data7 Leaves.box08 35 :=
  directPanel (l := Leaves.leaf13_17) (i := 4) (start := 30) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.2) replay.2.1 (by decide) rfl rfl verified35

theorem block (u : Nat) (h : 30 < u) (hu : u ≤ 35) : PositivePanel box8 Local.inputs[7] data7 Leaves.box08 u := by
  have e : u = 31 ∨ u = 32 ∨ u = 33 ∨ u = 34 ∨ u = 35 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result31
  · exact result32
  · exact result33
  · exact result34
  · exact result35
#print axioms replay
#print axioms block
end Joint104.Control.Full8At30
