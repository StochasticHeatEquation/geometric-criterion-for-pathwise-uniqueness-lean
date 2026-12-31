import Unified.Joint104.FastOutput
import Unified.Joint104.RunningPeak
import Unified.Joint104.Full3At0Out1

namespace Joint104.Control.Full3At0
open Literal Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data2.param.low.length = box3.nx*box3.nb := by decide +kernel

theorem groupCorrect : plainCheck box3 Local.inputs[2] Leaves.leaf3_18 data2 base0 vector0 1 (553864327311447 * 2^174) = true ∧
    plainCheck box3 Local.inputs[2] Leaves.leaf3_19 data2 base0 vector0 2 (553864327311447 * 2^174) = true ∧
    plainCheck box3 Local.inputs[2] Leaves.leaf3_20 data2 base0 vector0 3 (553864327311447 * 2^174) = true ∧
    plainCheck box3 Local.inputs[2] Leaves.leaf3_21 data2 base0 vector0 4 (553864327311447 * 2^174) = true := by
  simp only [plainCheck, blockConfig, runCharge, runMaximum]
  decide +kernel

theorem result2 : PositivePanel box3 Local.inputs[2] data2 Leaves.box03 2 :=
  single (l := Leaves.leaf3_18) (i := 1) (start := 0) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak0 matrixSize groupCorrect.1)

theorem result3 : PositivePanel box3 Local.inputs[2] data2 Leaves.box03 3 :=
  single (l := Leaves.leaf3_19) (i := 2) (start := 0) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak0 matrixSize groupCorrect.2.1)

theorem result4 : PositivePanel box3 Local.inputs[2] data2 Leaves.box03 4 :=
  single (l := Leaves.leaf3_20) (i := 3) (start := 0) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak0 matrixSize groupCorrect.2.2.1)

theorem result5 : PositivePanel box3 Local.inputs[2] data2 Leaves.box03 5 :=
  single (l := Leaves.leaf3_21) (i := 4) (start := 0) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak0 matrixSize groupCorrect.2.2.2)

theorem block (u : Nat) (h : 0 < u) (hu : u ≤ 5) : PositivePanel box3 Local.inputs[2] data2 Leaves.box03 u := by
  have e : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result1
  · exact result2
  · exact result3
  · exact result4
  · exact result5
#print axioms groupCorrect
#print axioms block
end Joint104.Control.Full3At0
