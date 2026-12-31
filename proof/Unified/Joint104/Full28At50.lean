import Unified.Joint104.RunPanel
import Unified.Joint104.RawPeak50
import Unified.Joint104.PositiveData26
import Unified.Joint104.ControlInput50
import Unified.Joint104.BasisBlock50
import Unified.Joint104.RunningPeak
import Unified.Joint104.Positive28Panel51
import Unified.Joint104.Positive28Panel52
import Unified.Joint104.Positive28Panel53
import Unified.Joint104.Positive28Panel54
import Unified.Joint104.Positive28Panel55

namespace Joint104.Control.Full28At50
open Literal Literal.ControlPack Literal.Nonzero.ControlPart28
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data26.param.low.length = 49 := by decide +kernel

theorem replay : checkProducts data26 base50 vector50 49 = true ∧
    configCharges data26 base50 vector50 49 cfg50 ∧
    (candidate data26 base50 vector50 49 0 == row51) = true ∧
    (candidate data26 base50 vector50 49 1 == row52) = true ∧
    (candidate data26 base50 vector50 49 2 == row53) = true ∧
    (candidate data26 base50 vector50 49 3 == row54) = true ∧
    (candidate data26 base50 vector50 49 4 == row55) = true := by
  unfold configCharges
  rw [parameterCharge_eq rawPeak50,runCharge,runMaximum]
  decide +kernel

theorem computed : Products 50 data26 base50 vector50 49 :=
  checkedProducts input50 basis50 replay.1

theorem result51 : PositivePanel box28 Local.inputs[26] data26 Leaves.box28 51 :=
  directPanel (l := Leaves.leaf47_18) (i := 0) (start := 50) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.1) replay.2.1 (by decide) rfl rfl verified51

theorem result52 : PositivePanel box28 Local.inputs[26] data26 Leaves.box28 52 :=
  directPanel (l := Leaves.leaf47_19) (i := 1) (start := 50) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.1) replay.2.1 (by decide) rfl rfl verified52

theorem result53 : PositivePanel box28 Local.inputs[26] data26 Leaves.box28 53 :=
  directPanel (l := Leaves.leaf47_20) (i := 2) (start := 50) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified53

theorem result54 : PositivePanel box28 Local.inputs[26] data26 Leaves.box28 54 :=
  directPanel (l := Leaves.leaf47_21) (i := 3) (start := 50) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.1) replay.2.1 (by decide) rfl rfl verified54

theorem result55 : PositivePanel box28 Local.inputs[26] data26 Leaves.box28 55 :=
  directPanel (l := Leaves.leaf47_22) (i := 4) (start := 50) (by decide) (by decide) rfl
    computed (linkedCandidate matrixSize replay.2.2.2.2.2.2) replay.2.1 (by decide) rfl rfl verified55

theorem block (u : Nat) (h : 50 < u) (hu : u ≤ 55) : PositivePanel box28 Local.inputs[26] data26 Leaves.box28 u := by
  have e : u = 51 ∨ u = 52 ∨ u = 53 ∨ u = 54 ∨ u = 55 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result51
  · exact result52
  · exact result53
  · exact result54
  · exact result55
#print axioms replay
#print axioms block
end Joint104.Control.Full28At50
