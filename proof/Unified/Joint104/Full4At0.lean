import Unified.Joint104.FastOutput
import Unified.Joint104.RunningPeak
import Unified.Joint104.RawPeak0
import Unified.Joint104.PositiveData03
import Unified.Joint104.ControlInput0
import Unified.Joint104.BasisBlock0
import Unified.Joint104.Leaves04

namespace Joint104.Control.Full4At0
open Literal Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data3.param.low.length = box4.nx*box4.nb := by decide +kernel

theorem groupCorrect : checkProducts data3 base0 vector0 63 = true ∧
    plainCheck box4 Local.inputs[3] Leaves.leaf5_9 data3 base0 vector0 0 (553864327311447 * 2^174) = true ∧
    plainCheck box4 Local.inputs[3] Leaves.leaf5_10 data3 base0 vector0 1 (553864327311447 * 2^174) = true ∧
    plainCheck box4 Local.inputs[3] Leaves.leaf5_11 data3 base0 vector0 2 (553864327311447 * 2^174) = true ∧
    plainCheck box4 Local.inputs[3] Leaves.leaf5_12 data3 base0 vector0 3 (553864327311447 * 2^174) = true ∧
    plainCheck box4 Local.inputs[3] Leaves.leaf5_13 data3 base0 vector0 4 (553864327311447 * 2^174) = true := by
  simp only [plainCheck, blockConfig, runCharge, runMaximum]
  decide +kernel

theorem allProducts : Products 0 data3 base0 vector0 63 :=
  checkedProducts input0 basis0 groupCorrect.1

theorem result1 : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 1 :=
  single (l := Leaves.leaf5_9) (i := 0) (start := 0) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak0 matrixSize groupCorrect.2.1)

theorem result2 : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 2 :=
  single (l := Leaves.leaf5_10) (i := 1) (start := 0) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak0 matrixSize groupCorrect.2.2.1)

theorem result3 : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 3 :=
  single (l := Leaves.leaf5_11) (i := 2) (start := 0) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak0 matrixSize groupCorrect.2.2.2.1)

theorem result4 : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 4 :=
  single (l := Leaves.leaf5_12) (i := 3) (start := 0) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak0 matrixSize groupCorrect.2.2.2.2.1)

theorem result5 : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 5 :=
  single (l := Leaves.leaf5_13) (i := 4) (start := 0) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak0 matrixSize groupCorrect.2.2.2.2.2)

theorem block (u : Nat) (h : 0 < u) (hu : u ≤ 5) : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 u := by
  have e : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result1
  · exact result2
  · exact result3
  · exact result4
  · exact result5
#print axioms groupCorrect
#print axioms block
end Joint104.Control.Full4At0
