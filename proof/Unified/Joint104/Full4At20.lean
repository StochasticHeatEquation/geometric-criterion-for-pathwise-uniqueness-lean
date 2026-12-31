import Unified.Joint104.FastOutput
import Unified.Joint104.RunningPeak
import Unified.Joint104.RawPeak20
import Unified.Joint104.PositiveData03
import Unified.Joint104.ControlInput20
import Unified.Joint104.BasisBlock20
import Unified.Joint104.Leaves04

namespace Joint104.Control.Full4At20
open Literal Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data3.param.low.length = box4.nx*box4.nb := by decide +kernel

theorem groupCorrect : checkProducts data3 base20 vector20 63 = true ∧
    plainCheck box4 Local.inputs[3] Leaves.leaf5_29 data3 base20 vector20 0 (553788306457507 * 2^174) = true ∧
    plainCheck box4 Local.inputs[3] Leaves.leaf5_30 data3 base20 vector20 1 (553788306457507 * 2^174) = true ∧
    plainCheck box4 Local.inputs[3] Leaves.leaf5_31 data3 base20 vector20 2 (553788306457507 * 2^174) = true ∧
    plainCheck box4 Local.inputs[3] Leaves.leaf6_0 data3 base20 vector20 3 (553788306457507 * 2^174) = true ∧
    plainCheck box4 Local.inputs[3] Leaves.leaf6_1 data3 base20 vector20 4 (553788306457507 * 2^174) = true := by
  simp only [plainCheck, blockConfig, runCharge, runMaximum]
  decide +kernel

theorem allProducts : Products 20 data3 base20 vector20 63 :=
  checkedProducts input20 basis20 groupCorrect.1

theorem result21 : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 21 :=
  single (l := Leaves.leaf5_29) (i := 0) (start := 20) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak20 matrixSize groupCorrect.2.1)

theorem result22 : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 22 :=
  single (l := Leaves.leaf5_30) (i := 1) (start := 20) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak20 matrixSize groupCorrect.2.2.1)

theorem result23 : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 23 :=
  single (l := Leaves.leaf5_31) (i := 2) (start := 20) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak20 matrixSize groupCorrect.2.2.2.1)

theorem result24 : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 24 :=
  single (l := Leaves.leaf6_0) (i := 3) (start := 20) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak20 matrixSize groupCorrect.2.2.2.2.1)

theorem result25 : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 25 :=
  single (l := Leaves.leaf6_1) (i := 4) (start := 20) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak20 matrixSize groupCorrect.2.2.2.2.2)

theorem block (u : Nat) (h : 20 < u) (hu : u ≤ 25) : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 u := by
  have e : u = 21 ∨ u = 22 ∨ u = 23 ∨ u = 24 ∨ u = 25 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result21
  · exact result22
  · exact result23
  · exact result24
  · exact result25
#print axioms groupCorrect
#print axioms block
end Joint104.Control.Full4At20
