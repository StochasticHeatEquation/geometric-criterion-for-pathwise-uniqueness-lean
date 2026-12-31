import Unified.Joint104.FastOutput
import Unified.Joint104.RunningPeak
import Unified.Joint104.RawPeak15
import Unified.Joint104.PositiveData06
import Unified.Joint104.ControlInput15
import Unified.Joint104.BasisBlock15
import Unified.Joint104.Leaves07

namespace Joint104.Control.Full7At15
open Literal Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data6.param.low.length = box7.nx*box7.nb := by decide +kernel

theorem groupCorrect : checkProducts data6 base15 vector15 120 = true ∧
    plainCheck box7 Local.inputs[6] Leaves.leaf11_3 data6 base15 vector15 0 (553854285026385 * 2^174) = true ∧
    plainCheck box7 Local.inputs[6] Leaves.leaf11_4 data6 base15 vector15 1 (553854285026385 * 2^174) = true ∧
    plainCheck box7 Local.inputs[6] Leaves.leaf11_5 data6 base15 vector15 2 (553854285026385 * 2^174) = true ∧
    plainCheck box7 Local.inputs[6] Leaves.leaf11_6 data6 base15 vector15 3 (553854285026385 * 2^174) = true ∧
    plainCheck box7 Local.inputs[6] Leaves.leaf11_7 data6 base15 vector15 4 (553854285026385 * 2^174) = true := by
  simp only [plainCheck, blockConfig, runCharge, runMaximum]
  decide +kernel

theorem allProducts : Products 15 data6 base15 vector15 120 :=
  checkedProducts input15 basis15 groupCorrect.1

theorem result16 : PositivePanel box7 Local.inputs[6] data6 Leaves.box07 16 :=
  single (l := Leaves.leaf11_3) (i := 0) (start := 15) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak15 matrixSize groupCorrect.2.1)

theorem result17 : PositivePanel box7 Local.inputs[6] data6 Leaves.box07 17 :=
  single (l := Leaves.leaf11_4) (i := 1) (start := 15) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak15 matrixSize groupCorrect.2.2.1)

theorem result18 : PositivePanel box7 Local.inputs[6] data6 Leaves.box07 18 :=
  single (l := Leaves.leaf11_5) (i := 2) (start := 15) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak15 matrixSize groupCorrect.2.2.2.1)

theorem result19 : PositivePanel box7 Local.inputs[6] data6 Leaves.box07 19 :=
  single (l := Leaves.leaf11_6) (i := 3) (start := 15) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak15 matrixSize groupCorrect.2.2.2.2.1)

theorem result20 : PositivePanel box7 Local.inputs[6] data6 Leaves.box07 20 :=
  single (l := Leaves.leaf11_7) (i := 4) (start := 15) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak15 matrixSize groupCorrect.2.2.2.2.2)

theorem block (u : Nat) (h : 15 < u) (hu : u ≤ 20) : PositivePanel box7 Local.inputs[6] data6 Leaves.box07 u := by
  have e : u = 16 ∨ u = 17 ∨ u = 18 ∨ u = 19 ∨ u = 20 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result16
  · exact result17
  · exact result18
  · exact result19
  · exact result20
#print axioms groupCorrect
#print axioms block
end Joint104.Control.Full7At15
