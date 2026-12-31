import Unified.Joint104.RunPanel
import Unified.Joint104.RawPeak35
import Unified.Joint104.PositiveData10
import Unified.Joint104.ControlInput35
import Unified.Joint104.BasisBlock35
import Unified.Joint104.RunningPeak
import Unified.Joint104.Positive12Panel36
import Unified.Joint104.Positive12Panel37
import Unified.Joint104.Positive12Panel38
import Unified.Joint104.Positive12Panel39
import Unified.Joint104.Positive12Panel40

namespace Joint104.Control.Full12At35
open Literal Literal.ControlPack Literal.Nonzero.ControlPart12
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data10.param.low.length = 90 := by decide +kernel

theorem replay : checkProducts data10 base35 vector35 90 = true ∧
    configCharges data10 base35 vector35 90 cfg35 ∧
    (candidate data10 base35 vector35 90 0 == row36) = true ∧
    (candidate data10 base35 vector35 90 1 == row37) = true ∧
    (candidate data10 base35 vector35 90 2 == row38) = true ∧
    (candidate data10 base35 vector35 90 3 == row39) = true ∧
    (candidate data10 base35 vector35 90 4 == row40) = true := by
  unfold configCharges
  rw [parameterCharge_eq rawPeak35,runCharge,runMaximum]
  decide +kernel

theorem computed : Products 35 data10 base35 vector35 90 :=
  checkedProducts input35 basis35 replay.1

theorem result36 : PositivePanel box12 Local.inputs[10] data10 Leaves.box12 36 :=
  directPanel (l := Leaves.leaf18_26) (i := 0) (start := 35) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.1) replay.2.1 (by decide) rfl rfl verified36

theorem result37 : PositivePanel box12 Local.inputs[10] data10 Leaves.box12 37 :=
  directPanel (l := Leaves.leaf18_27) (i := 1) (start := 35) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.1) replay.2.1 (by decide) rfl rfl verified37

theorem result38 : PositivePanel box12 Local.inputs[10] data10 Leaves.box12 38 :=
  directPanel (l := Leaves.leaf18_28) (i := 2) (start := 35) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified38

theorem result39 : PositivePanel box12 Local.inputs[10] data10 Leaves.box12 39 :=
  directPanel (l := Leaves.leaf18_29) (i := 3) (start := 35) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified39

theorem result40 : PositivePanel box12 Local.inputs[10] data10 Leaves.box12 40 :=
  directPanel (l := Leaves.leaf18_30) (i := 4) (start := 35) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.2) replay.2.1 (by decide) rfl rfl verified40

theorem block (u : Nat) (h : 35 < u) (hu : u ≤ 40) : PositivePanel box12 Local.inputs[10] data10 Leaves.box12 u := by
  have e : u = 36 ∨ u = 37 ∨ u = 38 ∨ u = 39 ∨ u = 40 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result36
  · exact result37
  · exact result38
  · exact result39
  · exact result40
#print axioms replay
#print axioms block
end Joint104.Control.Full12At35
