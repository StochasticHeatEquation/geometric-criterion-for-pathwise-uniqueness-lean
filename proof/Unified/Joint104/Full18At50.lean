import Unified.Joint104.FastOutput
import Unified.Joint104.RunningPeak
import Unified.Joint104.RawPeak50
import Unified.Joint104.PositiveData16
import Unified.Joint104.ControlInput50
import Unified.Joint104.BasisBlock50
import Unified.Joint104.Leaves18

namespace Joint104.Control.Full18At50
open Literal Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data16.param.low.length = box18.nx*box18.nb := by decide +kernel

theorem groupCorrect : checkProducts data16 base50 vector50 70 = true ∧
    pairCheck box18 Local.inputs[16] Leaves.leaf29_31 Leaves.leaf30_0 data16 base50 vector50 0 51 (225169971958707 * 2^174) = true ∧
    pairCheck box18 Local.inputs[16] Leaves.leaf30_1 Leaves.leaf30_2 data16 base50 vector50 1 52 (225169971958707 * 2^174) = true ∧
    pairCheck box18 Local.inputs[16] Leaves.leaf30_3 Leaves.leaf30_4 data16 base50 vector50 2 53 (225169971958707 * 2^174) = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf30_5 data16 base50 vector50 3 (225169971958707 * 2^174) = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf30_6 data16 base50 vector50 4 (225169971958707 * 2^174) = true := by
  simp only [plainCheck, pairCheck, blockConfig, runCharge, runMaximum]
  decide +kernel

theorem allProducts : Products 50 data16 base50 vector50 70 :=
  checkedProducts input50 basis50 groupCorrect.1

theorem result51 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 51 :=
  paired (l := Leaves.leaf29_31) (u := Leaves.leaf30_0) (i := 0) (start := 50) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (splitCheck rawPeak50 matrixSize groupCorrect.2.1)

theorem result52 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 52 :=
  paired (l := Leaves.leaf30_1) (u := Leaves.leaf30_2) (i := 1) (start := 50) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (splitCheck rawPeak50 matrixSize groupCorrect.2.2.1)

theorem result53 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 53 :=
  paired (l := Leaves.leaf30_3) (u := Leaves.leaf30_4) (i := 2) (start := 50) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (splitCheck rawPeak50 matrixSize groupCorrect.2.2.2.1)

theorem result54 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 54 :=
  single (l := Leaves.leaf30_5) (i := 3) (start := 50) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak50 matrixSize groupCorrect.2.2.2.2.1)

theorem result55 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 55 :=
  single (l := Leaves.leaf30_6) (i := 4) (start := 50) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak50 matrixSize groupCorrect.2.2.2.2.2)

theorem block (u : Nat) (h : 50 < u) (hu : u ≤ 55) : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 u := by
  have e : u = 51 ∨ u = 52 ∨ u = 53 ∨ u = 54 ∨ u = 55 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result51
  · exact result52
  · exact result53
  · exact result54
  · exact result55
#print axioms groupCorrect
#print axioms block
end Joint104.Control.Full18At50
