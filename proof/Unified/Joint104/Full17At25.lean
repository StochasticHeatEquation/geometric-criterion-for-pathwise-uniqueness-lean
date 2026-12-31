import Unified.Joint104.RunPanel
import Unified.Joint104.RawPeak25
import Unified.Joint104.PositiveData15
import Unified.Joint104.ControlInput25
import Unified.Joint104.BasisBlock25
import Unified.Joint104.RunningPeak
import Unified.Joint104.Positive17Panel26
import Unified.Joint104.Positive17Panel27
import Unified.Joint104.Positive17Panel28
import Unified.Joint104.Positive17Panel29
import Unified.Joint104.Positive17Panel30

namespace Joint104.Control.Full17At25
open Literal Literal.ControlPack Literal.Nonzero.ControlPart17
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data15.param.low.length = 63 := by decide +kernel

theorem replay : checkProducts data15 base25 vector25 63 = true ∧
    configCharges data15 base25 vector25 63 cfg25 ∧
    (candidate data15 base25 vector25 63 0 == row26) = true ∧
    (candidate data15 base25 vector25 63 1 == row27) = true ∧
    (candidate data15 base25 vector25 63 2 == row28) = true ∧
    (candidate data15 base25 vector25 63 3 == row29) = true ∧
    (candidate data15 base25 vector25 63 4 == row30) = true := by
  unfold configCharges
  rw [parameterCharge_eq rawPeak25,runCharge,runMaximum]
  decide +kernel

theorem computed : Products 25 data15 base25 vector25 63 :=
  checkedProducts input25 basis25 replay.1

theorem result26 : PositivePanel box17 Local.inputs[15] data15 Leaves.box17 26 :=
  directPanel (l := Leaves.leaf27_14) (i := 0) (start := 25) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.1) replay.2.1 (by decide) rfl rfl verified26

theorem result27 : PositivePanel box17 Local.inputs[15] data15 Leaves.box17 27 :=
  directPanel (l := Leaves.leaf27_15) (i := 1) (start := 25) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.1) replay.2.1 (by decide) rfl rfl verified27

theorem result28 : PositivePanel box17 Local.inputs[15] data15 Leaves.box17 28 :=
  directPanel (l := Leaves.leaf27_16) (i := 2) (start := 25) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified28

theorem result29 : PositivePanel box17 Local.inputs[15] data15 Leaves.box17 29 :=
  directPanel (l := Leaves.leaf27_17) (i := 3) (start := 25) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified29

theorem result30 : PositivePanel box17 Local.inputs[15] data15 Leaves.box17 30 :=
  directPanel (l := Leaves.leaf27_18) (i := 4) (start := 25) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.2) replay.2.1 (by decide) rfl rfl verified30

theorem block (u : Nat) (h : 25 < u) (hu : u ≤ 30) : PositivePanel box17 Local.inputs[15] data15 Leaves.box17 u := by
  have e : u = 26 ∨ u = 27 ∨ u = 28 ∨ u = 29 ∨ u = 30 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result26
  · exact result27
  · exact result28
  · exact result29
  · exact result30
#print axioms replay
#print axioms block
end Joint104.Control.Full17At25
