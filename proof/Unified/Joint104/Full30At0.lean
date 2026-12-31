import Unified.Joint104.RunPanel
import Unified.Joint104.RawPeak0
import Unified.Joint104.PositiveData28
import Unified.Joint104.ControlInput0
import Unified.Joint104.BasisBlock0
import Unified.Joint104.RunningPeak
import Unified.Joint104.Positive30Panel1
import Unified.Joint104.Positive30Panel2
import Unified.Joint104.Positive30Panel3
import Unified.Joint104.Positive30Panel4
import Unified.Joint104.Positive30Panel5

namespace Joint104.Control.Full30At0
open Literal Literal.ControlPack Literal.Nonzero.ControlPart30
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data28.param.low.length = 49 := by decide +kernel

theorem replay : checkProducts data28 base0 vector0 49 = true ∧
    configCharges data28 base0 vector0 49 cfg0 ∧
    (candidate data28 base0 vector0 49 0 == row1) = true ∧
    (candidate data28 base0 vector0 49 1 == row2) = true ∧
    (candidate data28 base0 vector0 49 2 == row3) = true ∧
    (candidate data28 base0 vector0 49 3 == row4) = true ∧
    (candidate data28 base0 vector0 49 4 == row5) = true := by
  unfold configCharges
  rw [parameterCharge_eq rawPeak0,runCharge,runMaximum]
  decide +kernel

theorem computed : Products 0 data28 base0 vector0 49 :=
  checkedProducts input0 basis0 replay.1

theorem result1 : PositivePanel box30 Local.inputs[28] data28 Leaves.box30 1 :=
  directPanel (l := Leaves.leaf49_16) (i := 0) (start := 0) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.1) replay.2.1 (by decide) rfl rfl verified1

theorem result2 : PositivePanel box30 Local.inputs[28] data28 Leaves.box30 2 :=
  directPanel (l := Leaves.leaf49_17) (i := 1) (start := 0) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.1) replay.2.1 (by decide) rfl rfl verified2

theorem result3 : PositivePanel box30 Local.inputs[28] data28 Leaves.box30 3 :=
  directPanel (l := Leaves.leaf49_18) (i := 2) (start := 0) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified3

theorem result4 : PositivePanel box30 Local.inputs[28] data28 Leaves.box30 4 :=
  directPanel (l := Leaves.leaf49_19) (i := 3) (start := 0) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified4

theorem result5 : PositivePanel box30 Local.inputs[28] data28 Leaves.box30 5 :=
  directPanel (l := Leaves.leaf49_20) (i := 4) (start := 0) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.2) replay.2.1 (by decide) rfl rfl verified5

theorem block (u : Nat) (h : 0 < u) (hu : u ≤ 5) : PositivePanel box30 Local.inputs[28] data28 Leaves.box30 u := by
  have e : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result1
  · exact result2
  · exact result3
  · exact result4
  · exact result5
#print axioms replay
#print axioms block
end Joint104.Control.Full30At0
