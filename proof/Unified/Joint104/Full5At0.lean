import Unified.Joint104.FastOutput
import Unified.Joint104.RunningPeak
import Unified.Joint104.RawPeak0
import Unified.Joint104.PositiveData04
import Unified.Joint104.ControlInput0
import Unified.Joint104.BasisBlock0
import Unified.Joint104.Leaves05

namespace Joint104.Control.Full5At0
open Literal Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data4.param.low.length = box5.nx*box5.nb := by decide +kernel

theorem groupCorrect : checkProducts data4 base0 vector0 70 = true ∧
    plainCheck box5 Local.inputs[4] Leaves.leaf7_1 data4 base0 vector0 0 (553864327311447 * 2^174) = true ∧
    plainCheck box5 Local.inputs[4] Leaves.leaf7_2 data4 base0 vector0 1 (553864327311447 * 2^174) = true ∧
    plainCheck box5 Local.inputs[4] Leaves.leaf7_3 data4 base0 vector0 2 (553864327311447 * 2^174) = true ∧
    plainCheck box5 Local.inputs[4] Leaves.leaf7_4 data4 base0 vector0 3 (553864327311447 * 2^174) = true ∧
    plainCheck box5 Local.inputs[4] Leaves.leaf7_5 data4 base0 vector0 4 (553864327311447 * 2^174) = true := by
  simp only [plainCheck, blockConfig, runCharge, runMaximum]
  decide +kernel

theorem allProducts : Products 0 data4 base0 vector0 70 :=
  checkedProducts input0 basis0 groupCorrect.1

theorem result1 : PositivePanel box5 Local.inputs[4] data4 Leaves.box05 1 :=
  single (l := Leaves.leaf7_1) (i := 0) (start := 0) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak0 matrixSize groupCorrect.2.1)

theorem result2 : PositivePanel box5 Local.inputs[4] data4 Leaves.box05 2 :=
  single (l := Leaves.leaf7_2) (i := 1) (start := 0) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak0 matrixSize groupCorrect.2.2.1)

theorem result3 : PositivePanel box5 Local.inputs[4] data4 Leaves.box05 3 :=
  single (l := Leaves.leaf7_3) (i := 2) (start := 0) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak0 matrixSize groupCorrect.2.2.2.1)

theorem result4 : PositivePanel box5 Local.inputs[4] data4 Leaves.box05 4 :=
  single (l := Leaves.leaf7_4) (i := 3) (start := 0) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak0 matrixSize groupCorrect.2.2.2.2.1)

theorem result5 : PositivePanel box5 Local.inputs[4] data4 Leaves.box05 5 :=
  single (l := Leaves.leaf7_5) (i := 4) (start := 0) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak0 matrixSize groupCorrect.2.2.2.2.2)

theorem block (u : Nat) (h : 0 < u) (hu : u ≤ 5) : PositivePanel box5 Local.inputs[4] data4 Leaves.box05 u := by
  have e : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result1
  · exact result2
  · exact result3
  · exact result4
  · exact result5
#print axioms groupCorrect
#print axioms block
end Joint104.Control.Full5At0
