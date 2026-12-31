import Unified.Joint104.FastOutput
import Unified.Joint104.RunningPeak
import Unified.Joint104.RawPeak0
import Unified.Joint104.PositiveData16
import Unified.Joint104.ControlInput0
import Unified.Joint104.BasisBlock0
import Unified.Joint104.Leaves18

namespace Joint104.Control.Full18At0
open Literal Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data16.param.low.length = box18.nx*box18.nb := by decide +kernel

theorem groupCorrect : checkProducts data16 base0 vector0 70 = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf28_13 data16 base0 vector0 0 (553864327311447 * 2^174) = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf28_14 data16 base0 vector0 1 (553864327311447 * 2^174) = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf28_15 data16 base0 vector0 2 (553864327311447 * 2^174) = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf28_16 data16 base0 vector0 3 (553864327311447 * 2^174) = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf28_17 data16 base0 vector0 4 (553864327311447 * 2^174) = true := by
  simp only [plainCheck, blockConfig, runCharge, runMaximum]
  decide +kernel

theorem allProducts : Products 0 data16 base0 vector0 70 :=
  checkedProducts input0 basis0 groupCorrect.1

theorem result1 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 1 :=
  single (l := Leaves.leaf28_13) (i := 0) (start := 0) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak0 matrixSize groupCorrect.2.1)

theorem result2 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 2 :=
  single (l := Leaves.leaf28_14) (i := 1) (start := 0) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak0 matrixSize groupCorrect.2.2.1)

theorem result3 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 3 :=
  single (l := Leaves.leaf28_15) (i := 2) (start := 0) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak0 matrixSize groupCorrect.2.2.2.1)

theorem result4 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 4 :=
  single (l := Leaves.leaf28_16) (i := 3) (start := 0) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak0 matrixSize groupCorrect.2.2.2.2.1)

theorem result5 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 5 :=
  single (l := Leaves.leaf28_17) (i := 4) (start := 0) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak0 matrixSize groupCorrect.2.2.2.2.2)

theorem block (u : Nat) (h : 0 < u) (hu : u ≤ 5) : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 u := by
  have e : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result1
  · exact result2
  · exact result3
  · exact result4
  · exact result5
#print axioms groupCorrect
#print axioms block
end Joint104.Control.Full18At0
