import Unified.Joint104.RunPanel
import Unified.Joint104.RawPeak0
import Unified.Joint104.PositiveData18
import Unified.Joint104.ControlInput0
import Unified.Joint104.BasisBlock0
import Unified.Joint104.RunningPeak
import Unified.Joint104.Positive20Panel1
import Unified.Joint104.Positive20Panel2
import Unified.Joint104.Positive20Panel3
import Unified.Joint104.Positive20Panel4
import Unified.Joint104.Positive20Panel5

namespace Joint104.Control.Full20At0
open Literal Literal.ControlPack Literal.Nonzero.ControlPart20
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data18.param.low.length = 72 := by decide +kernel

theorem replay : checkProducts data18 base0 vector0 72 = true ∧
    configCharges data18 base0 vector0 72 cfg0 ∧
    (candidate data18 base0 vector0 72 0 == row1) = true ∧
    (candidate data18 base0 vector0 72 1 == row2) = true ∧
    (candidate data18 base0 vector0 72 2 == row3) = true ∧
    (candidate data18 base0 vector0 72 3 == row4) = true ∧
    (candidate data18 base0 vector0 72 4 == row5) = true := by
  unfold configCharges
  rw [parameterCharge_eq rawPeak0,runCharge,runMaximum]
  decide +kernel

theorem computed : Products 0 data18 base0 vector0 72 :=
  checkedProducts input0 basis0 replay.1

theorem result1 : PositivePanel box20 Local.inputs[18] data18 Leaves.box20 1 :=
  directPanel (l := Leaves.leaf32_0) (i := 0) (start := 0) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.1) replay.2.1 (by decide) rfl rfl verified1

theorem result2 : PositivePanel box20 Local.inputs[18] data18 Leaves.box20 2 :=
  directPanel (l := Leaves.leaf32_1) (i := 1) (start := 0) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.1) replay.2.1 (by decide) rfl rfl verified2

theorem result3 : PositivePanel box20 Local.inputs[18] data18 Leaves.box20 3 :=
  directPanel (l := Leaves.leaf32_2) (i := 2) (start := 0) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified3

theorem result4 : PositivePanel box20 Local.inputs[18] data18 Leaves.box20 4 :=
  directPanel (l := Leaves.leaf32_3) (i := 3) (start := 0) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified4

theorem result5 : PositivePanel box20 Local.inputs[18] data18 Leaves.box20 5 :=
  directPanel (l := Leaves.leaf32_4) (i := 4) (start := 0) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.2) replay.2.1 (by decide) rfl rfl verified5

theorem block (u : Nat) (h : 0 < u) (hu : u ≤ 5) : PositivePanel box20 Local.inputs[18] data18 Leaves.box20 u := by
  have e : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result1
  · exact result2
  · exact result3
  · exact result4
  · exact result5
#print axioms replay
#print axioms block
end Joint104.Control.Full20At0
