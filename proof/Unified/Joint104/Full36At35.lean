import Unified.Joint104.RunPanel
import Unified.Joint104.RawPeak35
import Unified.Joint104.PositiveData34
import Unified.Joint104.ControlInput35
import Unified.Joint104.BasisBlock35
import Unified.Joint104.RunningPeak
import Unified.Joint104.Positive36Panel36
import Unified.Joint104.Positive36Panel37
import Unified.Joint104.Positive36Panel38
import Unified.Joint104.Positive36Panel39
import Unified.Joint104.Positive36Panel40

namespace Joint104.Control.Full36At35
open Literal Literal.ControlPack Literal.Nonzero.ControlPart36
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data34.param.low.length = 36 := by decide +kernel

theorem replay : checkProducts data34 base35 vector35 36 = true ∧
    configCharges data34 base35 vector35 36 cfg35 ∧
    (candidate data34 base35 vector35 36 0 == row36) = true ∧
    (candidate data34 base35 vector35 36 1 == row37) = true ∧
    (candidate data34 base35 vector35 36 2 == row38) = true ∧
    (candidate data34 base35 vector35 36 3 == row39) = true ∧
    (candidate data34 base35 vector35 36 4 == row40) = true := by
  unfold configCharges
  rw [parameterCharge_eq rawPeak35,runCharge,runMaximum]
  decide +kernel

theorem computed : Products 35 data34 base35 vector35 36 :=
  checkedProducts input35 basis35 replay.1

theorem result36 : PositivePanel box36 Local.inputs[34] data34 Leaves.box36 36 :=
  directPanel (l := Leaves.leaf61_3) (i := 0) (start := 35) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.1) replay.2.1 (by decide) rfl rfl verified36

theorem result37 : PositivePanel box36 Local.inputs[34] data34 Leaves.box36 37 :=
  directPanel (l := Leaves.leaf61_4) (i := 1) (start := 35) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.1) replay.2.1 (by decide) rfl rfl verified37

theorem result38 : PositivePanel box36 Local.inputs[34] data34 Leaves.box36 38 :=
  directPanel (l := Leaves.leaf61_5) (i := 2) (start := 35) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified38

theorem result39 : PositivePanel box36 Local.inputs[34] data34 Leaves.box36 39 :=
  directPanel (l := Leaves.leaf61_6) (i := 3) (start := 35) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified39

theorem result40 : PositivePanel box36 Local.inputs[34] data34 Leaves.box36 40 :=
  directPanel (l := Leaves.leaf61_7) (i := 4) (start := 35) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.2) replay.2.1 (by decide) rfl rfl verified40

theorem block (u : Nat) (h : 35 < u) (hu : u ≤ 40) : PositivePanel box36 Local.inputs[34] data34 Leaves.box36 u := by
  have e : u = 36 ∨ u = 37 ∨ u = 38 ∨ u = 39 ∨ u = 40 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result36
  · exact result37
  · exact result38
  · exact result39
  · exact result40
#print axioms replay
#print axioms block
end Joint104.Control.Full36At35
