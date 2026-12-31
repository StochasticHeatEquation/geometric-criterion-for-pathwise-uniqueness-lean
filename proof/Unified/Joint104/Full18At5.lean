import Unified.Joint104.FastOutput
import Unified.Joint104.RunningPeak
import Unified.Joint104.RawPeak5
import Unified.Joint104.PositiveData16
import Unified.Joint104.ControlInput5
import Unified.Joint104.BasisBlock5
import Unified.Joint104.Leaves18

namespace Joint104.Control.Full18At5
open Literal Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data16.param.low.length = box18.nx*box18.nb := by decide +kernel

theorem groupCorrect : checkProducts data16 base5 vector5 70 = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf28_18 data16 base5 vector5 0 (553864175370357 * 2^174) = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf28_19 data16 base5 vector5 1 (553864175370357 * 2^174) = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf28_20 data16 base5 vector5 2 (553864175370357 * 2^174) = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf28_21 data16 base5 vector5 3 (553864175370357 * 2^174) = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf28_22 data16 base5 vector5 4 (553864175370357 * 2^174) = true := by
  simp only [plainCheck, blockConfig, runCharge, runMaximum]
  decide +kernel

theorem allProducts : Products 5 data16 base5 vector5 70 :=
  checkedProducts input5 basis5 groupCorrect.1

theorem result6 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 6 :=
  single (l := Leaves.leaf28_18) (i := 0) (start := 5) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak5 matrixSize groupCorrect.2.1)

theorem result7 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 7 :=
  single (l := Leaves.leaf28_19) (i := 1) (start := 5) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak5 matrixSize groupCorrect.2.2.1)

theorem result8 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 8 :=
  single (l := Leaves.leaf28_20) (i := 2) (start := 5) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak5 matrixSize groupCorrect.2.2.2.1)

theorem result9 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 9 :=
  single (l := Leaves.leaf28_21) (i := 3) (start := 5) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak5 matrixSize groupCorrect.2.2.2.2.1)

theorem result10 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 10 :=
  single (l := Leaves.leaf28_22) (i := 4) (start := 5) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak5 matrixSize groupCorrect.2.2.2.2.2)

theorem block (u : Nat) (h : 5 < u) (hu : u ≤ 10) : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 u := by
  have e : u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 ∨ u = 10 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result6
  · exact result7
  · exact result8
  · exact result9
  · exact result10
#print axioms groupCorrect
#print axioms block
end Joint104.Control.Full18At5
