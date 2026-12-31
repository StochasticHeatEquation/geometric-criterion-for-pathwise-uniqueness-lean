import Unified.Joint104.FastOutput
import Unified.Joint104.RunningPeak
import Unified.Joint104.RawPeak5
import Unified.Joint104.PositiveData04
import Unified.Joint104.ControlInput5
import Unified.Joint104.BasisBlock5
import Unified.Joint104.Leaves05

namespace Joint104.Control.Full5At5
open Literal Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data4.param.low.length = box5.nx*box5.nb := by decide +kernel

theorem groupCorrect : checkProducts data4 base5 vector5 70 = true ∧
    plainCheck box5 Local.inputs[4] Leaves.leaf7_6 data4 base5 vector5 0 (553864175370357 * 2^174) = true ∧
    plainCheck box5 Local.inputs[4] Leaves.leaf7_7 data4 base5 vector5 1 (553864175370357 * 2^174) = true ∧
    plainCheck box5 Local.inputs[4] Leaves.leaf7_8 data4 base5 vector5 2 (553864175370357 * 2^174) = true ∧
    plainCheck box5 Local.inputs[4] Leaves.leaf7_9 data4 base5 vector5 3 (553864175370357 * 2^174) = true ∧
    plainCheck box5 Local.inputs[4] Leaves.leaf7_10 data4 base5 vector5 4 (553864175370357 * 2^174) = true := by
  simp only [plainCheck, blockConfig, runCharge, runMaximum]
  decide +kernel

theorem allProducts : Products 5 data4 base5 vector5 70 :=
  checkedProducts input5 basis5 groupCorrect.1

theorem result6 : PositivePanel box5 Local.inputs[4] data4 Leaves.box05 6 :=
  single (l := Leaves.leaf7_6) (i := 0) (start := 5) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak5 matrixSize groupCorrect.2.1)

theorem result7 : PositivePanel box5 Local.inputs[4] data4 Leaves.box05 7 :=
  single (l := Leaves.leaf7_7) (i := 1) (start := 5) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak5 matrixSize groupCorrect.2.2.1)

theorem result8 : PositivePanel box5 Local.inputs[4] data4 Leaves.box05 8 :=
  single (l := Leaves.leaf7_8) (i := 2) (start := 5) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak5 matrixSize groupCorrect.2.2.2.1)

theorem result9 : PositivePanel box5 Local.inputs[4] data4 Leaves.box05 9 :=
  single (l := Leaves.leaf7_9) (i := 3) (start := 5) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak5 matrixSize groupCorrect.2.2.2.2.1)

theorem result10 : PositivePanel box5 Local.inputs[4] data4 Leaves.box05 10 :=
  single (l := Leaves.leaf7_10) (i := 4) (start := 5) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak5 matrixSize groupCorrect.2.2.2.2.2)

theorem block (u : Nat) (h : 5 < u) (hu : u ≤ 10) : PositivePanel box5 Local.inputs[4] data4 Leaves.box05 u := by
  have e : u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 ∨ u = 10 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result6
  · exact result7
  · exact result8
  · exact result9
  · exact result10
#print axioms groupCorrect
#print axioms block
end Joint104.Control.Full5At5
