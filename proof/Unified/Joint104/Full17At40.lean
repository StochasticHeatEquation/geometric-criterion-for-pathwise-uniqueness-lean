import Unified.Joint104.RunPanel
import Unified.Joint104.RawPeak40
import Unified.Joint104.PositiveData15
import Unified.Joint104.ControlInput40
import Unified.Joint104.BasisBlock40
import Unified.Joint104.RunningPeak
import Unified.Joint104.Positive17Panel41
import Unified.Joint104.Positive17Panel42
import Unified.Joint104.Positive17Panel43
import Unified.Joint104.Positive17Panel44
import Unified.Joint104.Positive17Panel45

namespace Joint104.Control.Full17At40
open Literal Literal.ControlPack Literal.Nonzero.ControlPart17
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data15.param.low.length = 63 := by decide +kernel

theorem replay : checkProducts data15 base40 vector40 63 = true ∧
    configCharges data15 base40 vector40 63 cfg40 ∧
    (candidate data15 base40 vector40 63 0 == row41) = true ∧
    (candidate data15 base40 vector40 63 1 == row42) = true ∧
    (candidate data15 base40 vector40 63 2 == row43) = true ∧
    (candidate data15 base40 vector40 63 3 == row44) = true ∧
    (candidate data15 base40 vector40 63 4 == row45) = true := by
  unfold configCharges
  rw [parameterCharge_eq rawPeak40,runCharge,runMaximum]
  decide +kernel

theorem computed : Products 40 data15 base40 vector40 63 :=
  checkedProducts input40 basis40 replay.1

theorem result41 : PositivePanel box17 Local.inputs[15] data15 Leaves.box17 41 :=
  directPanel (l := Leaves.leaf27_29) (i := 0) (start := 40) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.1) replay.2.1 (by decide) rfl rfl verified41

theorem result42 : PositivePanel box17 Local.inputs[15] data15 Leaves.box17 42 :=
  directPanel (l := Leaves.leaf27_30) (i := 1) (start := 40) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.1) replay.2.1 (by decide) rfl rfl verified42

theorem result43 : PositivePanel box17 Local.inputs[15] data15 Leaves.box17 43 :=
  directPanel (l := Leaves.leaf27_31) (i := 2) (start := 40) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified43

theorem result44 : PositivePanel box17 Local.inputs[15] data15 Leaves.box17 44 :=
  directPanel (l := Leaves.leaf28_0) (i := 3) (start := 40) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified44

theorem result45 : PositivePanel box17 Local.inputs[15] data15 Leaves.box17 45 :=
  directPanel (l := Leaves.leaf28_1) (i := 4) (start := 40) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.2) replay.2.1 (by decide) rfl rfl verified45

theorem block (u : Nat) (h : 40 < u) (hu : u ≤ 45) : PositivePanel box17 Local.inputs[15] data15 Leaves.box17 u := by
  have e : u = 41 ∨ u = 42 ∨ u = 43 ∨ u = 44 ∨ u = 45 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result41
  · exact result42
  · exact result43
  · exact result44
  · exact result45
#print axioms replay
#print axioms block
end Joint104.Control.Full17At40
