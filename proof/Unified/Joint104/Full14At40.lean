import Unified.Joint104.RunPanel
import Unified.Joint104.RawPeak40
import Unified.Joint104.PositiveData12
import Unified.Joint104.ControlInput40
import Unified.Joint104.BasisBlock40
import Unified.Joint104.RunningPeak
import Unified.Joint104.Positive14Panel41
import Unified.Joint104.Positive14Panel42
import Unified.Joint104.Positive14Panel43
import Unified.Joint104.Positive14Panel44
import Unified.Joint104.Positive14Panel45

namespace Joint104.Control.Full14At40
open Literal Literal.ControlPack Literal.Nonzero.ControlPart14
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data12.param.low.length = 64 := by decide +kernel

theorem replay : checkProducts data12 base40 vector40 64 = true ∧
    configCharges data12 base40 vector40 64 cfg40 ∧
    (candidate data12 base40 vector40 64 0 == row41) = true ∧
    (candidate data12 base40 vector40 64 1 == row42) = true ∧
    (candidate data12 base40 vector40 64 2 == row43) = true ∧
    (candidate data12 base40 vector40 64 3 == row44) = true ∧
    (candidate data12 base40 vector40 64 4 == row45) = true := by
  unfold configCharges
  rw [parameterCharge_eq rawPeak40,runCharge,runMaximum]
  decide +kernel

theorem computed : Products 40 data12 base40 vector40 64 :=
  checkedProducts input40 basis40 replay.1

theorem result41 : PositivePanel box14 Local.inputs[12] data12 Leaves.box14 41 :=
  directPanel (l := Leaves.leaf22_15) (i := 0) (start := 40) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.1) replay.2.1 (by decide) rfl rfl verified41

theorem result42 : PositivePanel box14 Local.inputs[12] data12 Leaves.box14 42 :=
  directPanel (l := Leaves.leaf22_16) (i := 1) (start := 40) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.1) replay.2.1 (by decide) rfl rfl verified42

theorem result43 : PositivePanel box14 Local.inputs[12] data12 Leaves.box14 43 :=
  directPanel (l := Leaves.leaf22_17) (i := 2) (start := 40) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified43

theorem result44 : PositivePanel box14 Local.inputs[12] data12 Leaves.box14 44 :=
  directPanel (l := Leaves.leaf22_18) (i := 3) (start := 40) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified44

theorem result45 : PositivePanel box14 Local.inputs[12] data12 Leaves.box14 45 :=
  directPanel (l := Leaves.leaf22_19) (i := 4) (start := 40) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.2) replay.2.1 (by decide) rfl rfl verified45

theorem block (u : Nat) (h : 40 < u) (hu : u ≤ 45) : PositivePanel box14 Local.inputs[12] data12 Leaves.box14 u := by
  have e : u = 41 ∨ u = 42 ∨ u = 43 ∨ u = 44 ∨ u = 45 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result41
  · exact result42
  · exact result43
  · exact result44
  · exact result45
#print axioms replay
#print axioms block
end Joint104.Control.Full14At40
