import Unified.Joint104.RunPanel
import Unified.Joint104.RawPeak40
import Unified.Joint104.PositiveData32
import Unified.Joint104.ControlInput40
import Unified.Joint104.BasisBlock40
import Unified.Joint104.RunningPeak
import Unified.Joint104.Positive34Panel41
import Unified.Joint104.Positive34Panel42
import Unified.Joint104.Positive34Panel43
import Unified.Joint104.Positive34Panel44
import Unified.Joint104.Positive34Panel45

namespace Joint104.Control.Full34At40
open Literal Literal.ControlPack Literal.Nonzero.ControlPart34
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data32.param.low.length = 42 := by decide +kernel

theorem replay : checkProducts data32 base40 vector40 42 = true ∧
    configCharges data32 base40 vector40 42 cfg40 ∧
    (candidate data32 base40 vector40 42 0 == row41) = true ∧
    (candidate data32 base40 vector40 42 1 == row42) = true ∧
    (candidate data32 base40 vector40 42 2 == row43) = true ∧
    (candidate data32 base40 vector40 42 3 == row44) = true ∧
    (candidate data32 base40 vector40 42 4 == row45) = true := by
  unfold configCharges
  rw [parameterCharge_eq rawPeak40,runCharge,runMaximum]
  decide +kernel

theorem computed : Products 40 data32 base40 vector40 42 :=
  checkedProducts input40 basis40 replay.1

theorem result41 : PositivePanel box34 Local.inputs[32] data32 Leaves.box34 41 :=
  directPanel (l := Leaves.leaf57_24) (i := 0) (start := 40) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.1) replay.2.1 (by decide) rfl rfl verified41

theorem result42 : PositivePanel box34 Local.inputs[32] data32 Leaves.box34 42 :=
  directPanel (l := Leaves.leaf57_25) (i := 1) (start := 40) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.1) replay.2.1 (by decide) rfl rfl verified42

theorem result43 : PositivePanel box34 Local.inputs[32] data32 Leaves.box34 43 :=
  directPanel (l := Leaves.leaf57_26) (i := 2) (start := 40) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified43

theorem result44 : PositivePanel box34 Local.inputs[32] data32 Leaves.box34 44 :=
  directPanel (l := Leaves.leaf57_27) (i := 3) (start := 40) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified44

theorem result45 : PositivePanel box34 Local.inputs[32] data32 Leaves.box34 45 :=
  directPanel (l := Leaves.leaf57_28) (i := 4) (start := 40) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.2) replay.2.1 (by decide) rfl rfl verified45

theorem block (u : Nat) (h : 40 < u) (hu : u ≤ 45) : PositivePanel box34 Local.inputs[32] data32 Leaves.box34 u := by
  have e : u = 41 ∨ u = 42 ∨ u = 43 ∨ u = 44 ∨ u = 45 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result41
  · exact result42
  · exact result43
  · exact result44
  · exact result45
#print axioms replay
#print axioms block
end Joint104.Control.Full34At40
