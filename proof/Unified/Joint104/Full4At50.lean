import Unified.Joint104.FastOutput
import Unified.Joint104.RunningPeak
import Unified.Joint104.RawPeak50
import Unified.Joint104.PositiveData03
import Unified.Joint104.ControlInput50
import Unified.Joint104.BasisBlock50
import Unified.Joint104.Leaves04

namespace Joint104.Control.Full4At50
open Literal Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data3.param.low.length = box4.nx*box4.nb := by decide +kernel

theorem groupCorrect : checkProducts data3 base50 vector50 63 = true ∧
    plainCheck box4 Local.inputs[3] Leaves.leaf6_27 data3 base50 vector50 0 (225169971958707 * 2^174) = true ∧
    plainCheck box4 Local.inputs[3] Leaves.leaf6_28 data3 base50 vector50 1 (225169971958707 * 2^174) = true ∧
    plainCheck box4 Local.inputs[3] Leaves.leaf6_29 data3 base50 vector50 2 (225169971958707 * 2^174) = true ∧
    plainCheck box4 Local.inputs[3] Leaves.leaf6_30 data3 base50 vector50 3 (225169971958707 * 2^174) = true ∧
    plainCheck box4 Local.inputs[3] Leaves.leaf6_31 data3 base50 vector50 4 (225169971958707 * 2^174) = true := by
  simp only [plainCheck, blockConfig, runCharge, runMaximum]
  decide +kernel

theorem allProducts : Products 50 data3 base50 vector50 63 :=
  checkedProducts input50 basis50 groupCorrect.1

theorem result51 : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 51 :=
  single (l := Leaves.leaf6_27) (i := 0) (start := 50) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak50 matrixSize groupCorrect.2.1)

theorem result52 : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 52 :=
  single (l := Leaves.leaf6_28) (i := 1) (start := 50) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak50 matrixSize groupCorrect.2.2.1)

theorem result53 : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 53 :=
  single (l := Leaves.leaf6_29) (i := 2) (start := 50) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak50 matrixSize groupCorrect.2.2.2.1)

theorem result54 : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 54 :=
  single (l := Leaves.leaf6_30) (i := 3) (start := 50) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak50 matrixSize groupCorrect.2.2.2.2.1)

theorem result55 : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 55 :=
  single (l := Leaves.leaf6_31) (i := 4) (start := 50) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak50 matrixSize groupCorrect.2.2.2.2.2)

theorem block (u : Nat) (h : 50 < u) (hu : u ≤ 55) : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 u := by
  have e : u = 51 ∨ u = 52 ∨ u = 53 ∨ u = 54 ∨ u = 55 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result51
  · exact result52
  · exact result53
  · exact result54
  · exact result55
#print axioms groupCorrect
#print axioms block
end Joint104.Control.Full4At50
