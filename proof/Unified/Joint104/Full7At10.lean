import Unified.Joint104.FastOutput
import Unified.Joint104.RunningPeak
import Unified.Joint104.RawPeak10
import Unified.Joint104.PositiveData06
import Unified.Joint104.ControlInput10
import Unified.Joint104.BasisBlock10
import Unified.Joint104.Leaves07

namespace Joint104.Control.Full7At10
open Literal Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data6.param.low.length = box7.nx*box7.nb := by decide +kernel

theorem groupCorrect : checkProducts data6 base10 vector10 120 = true ∧
    plainCheck box7 Local.inputs[6] Leaves.leaf10_30 data6 base10 vector10 0 (553863022421085 * 2^174) = true ∧
    plainCheck box7 Local.inputs[6] Leaves.leaf10_31 data6 base10 vector10 1 (553863022421085 * 2^174) = true ∧
    plainCheck box7 Local.inputs[6] Leaves.leaf11_0 data6 base10 vector10 2 (553863022421085 * 2^174) = true ∧
    plainCheck box7 Local.inputs[6] Leaves.leaf11_1 data6 base10 vector10 3 (553863022421085 * 2^174) = true ∧
    plainCheck box7 Local.inputs[6] Leaves.leaf11_2 data6 base10 vector10 4 (553863022421085 * 2^174) = true := by
  simp only [plainCheck, blockConfig, runCharge, runMaximum]
  decide +kernel

theorem allProducts : Products 10 data6 base10 vector10 120 :=
  checkedProducts input10 basis10 groupCorrect.1

theorem result11 : PositivePanel box7 Local.inputs[6] data6 Leaves.box07 11 :=
  single (l := Leaves.leaf10_30) (i := 0) (start := 10) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak10 matrixSize groupCorrect.2.1)

theorem result12 : PositivePanel box7 Local.inputs[6] data6 Leaves.box07 12 :=
  single (l := Leaves.leaf10_31) (i := 1) (start := 10) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak10 matrixSize groupCorrect.2.2.1)

theorem result13 : PositivePanel box7 Local.inputs[6] data6 Leaves.box07 13 :=
  single (l := Leaves.leaf11_0) (i := 2) (start := 10) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak10 matrixSize groupCorrect.2.2.2.1)

theorem result14 : PositivePanel box7 Local.inputs[6] data6 Leaves.box07 14 :=
  single (l := Leaves.leaf11_1) (i := 3) (start := 10) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak10 matrixSize groupCorrect.2.2.2.2.1)

theorem result15 : PositivePanel box7 Local.inputs[6] data6 Leaves.box07 15 :=
  single (l := Leaves.leaf11_2) (i := 4) (start := 10) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak10 matrixSize groupCorrect.2.2.2.2.2)

theorem block (u : Nat) (h : 10 < u) (hu : u ≤ 15) : PositivePanel box7 Local.inputs[6] data6 Leaves.box07 u := by
  have e : u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 ∨ u = 15 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result11
  · exact result12
  · exact result13
  · exact result14
  · exact result15
#print axioms groupCorrect
#print axioms block
end Joint104.Control.Full7At10
