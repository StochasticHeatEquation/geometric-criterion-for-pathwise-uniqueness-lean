import Unified.Joint104.RunPanel
import Unified.Joint104.RawPeak35
import Unified.Joint104.PositiveData19
import Unified.Joint104.ControlInput35
import Unified.Joint104.BasisBlock35
import Unified.Joint104.RunningPeak
import Unified.Joint104.Positive21Panel36
import Unified.Joint104.Positive21Panel37
import Unified.Joint104.Positive21Panel38
import Unified.Joint104.Positive21Panel39
import Unified.Joint104.Positive21Panel40

namespace Joint104.Control.Full21At35
open Literal Literal.ControlPack Literal.Nonzero.ControlPart21
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data19.param.low.length = 63 := by decide +kernel

theorem replay : checkProducts data19 base35 vector35 63 = true ∧
    configCharges data19 base35 vector35 63 cfg35 ∧
    (candidate data19 base35 vector35 63 0 == row36) = true ∧
    (candidate data19 base35 vector35 63 1 == row37) = true ∧
    (candidate data19 base35 vector35 63 2 == row38) = true ∧
    (candidate data19 base35 vector35 63 3 == row39) = true ∧
    (candidate data19 base35 vector35 63 4 == row40) = true := by
  unfold configCharges
  rw [parameterCharge_eq rawPeak35,runCharge,runMaximum]
  decide +kernel

theorem computed : Products 35 data19 base35 vector35 63 :=
  checkedProducts input35 basis35 replay.1

theorem result36 : PositivePanel box21 Local.inputs[19] data19 Leaves.box21 36 :=
  directPanel (l := Leaves.leaf34_27) (i := 0) (start := 35) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.1) replay.2.1 (by decide) rfl rfl verified36

theorem result37 : PositivePanel box21 Local.inputs[19] data19 Leaves.box21 37 :=
  directPanel (l := Leaves.leaf34_28) (i := 1) (start := 35) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.1) replay.2.1 (by decide) rfl rfl verified37

theorem result38 : PositivePanel box21 Local.inputs[19] data19 Leaves.box21 38 :=
  directPanel (l := Leaves.leaf34_29) (i := 2) (start := 35) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified38

theorem result39 : PositivePanel box21 Local.inputs[19] data19 Leaves.box21 39 :=
  directPanel (l := Leaves.leaf34_30) (i := 3) (start := 35) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified39

theorem result40 : PositivePanel box21 Local.inputs[19] data19 Leaves.box21 40 :=
  directPanel (l := Leaves.leaf34_31) (i := 4) (start := 35) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.2) replay.2.1 (by decide) rfl rfl verified40

theorem block (u : Nat) (h : 35 < u) (hu : u ≤ 40) : PositivePanel box21 Local.inputs[19] data19 Leaves.box21 u := by
  have e : u = 36 ∨ u = 37 ∨ u = 38 ∨ u = 39 ∨ u = 40 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result36
  · exact result37
  · exact result38
  · exact result39
  · exact result40
#print axioms replay
#print axioms block
end Joint104.Control.Full21At35
