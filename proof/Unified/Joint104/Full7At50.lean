import Unified.Joint104.FastOutput
import Unified.Joint104.RunningPeak
import Unified.Joint104.RawPeak50
import Unified.Joint104.PositiveData06
import Unified.Joint104.ControlInput50
import Unified.Joint104.BasisBlock50
import Unified.Joint104.Leaves07

namespace Joint104.Control.Full7At50
open Literal Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data6.param.low.length = box7.nx*box7.nb := by decide +kernel

theorem firstTwo : pairCheck box7 Local.inputs[6] Leaves.leaf12_6 Leaves.leaf12_7 data6 base50 vector50 0 51 (225169971958707 * 2^174) = true ∧
    pairCheck box7 Local.inputs[6] Leaves.leaf12_8 Leaves.leaf12_9 data6 base50 vector50 1 52 (225169971958707 * 2^174) = true := by
  simp only [pairCheck, blockConfig, runCharge, runMaximum]
  decide +kernel

theorem remaining : checkProducts data6 base50 vector50 120 = true ∧
    pairCheck box7 Local.inputs[6] Leaves.leaf12_10 Leaves.leaf12_11 data6 base50 vector50 2 53 (225169971958707 * 2^174) = true ∧
    plainCheck box7 Local.inputs[6] Leaves.leaf12_12 data6 base50 vector50 3 (225169971958707 * 2^174) = true ∧
    plainCheck box7 Local.inputs[6] Leaves.leaf12_13 data6 base50 vector50 4 (225169971958707 * 2^174) = true := by
  simp only [plainCheck, pairCheck, blockConfig, runCharge, runMaximum]
  decide +kernel

theorem groupCorrect : checkProducts data6 base50 vector50 120 = true ∧
    pairCheck box7 Local.inputs[6] Leaves.leaf12_6 Leaves.leaf12_7 data6 base50 vector50 0 51 (225169971958707 * 2^174) = true ∧
    pairCheck box7 Local.inputs[6] Leaves.leaf12_8 Leaves.leaf12_9 data6 base50 vector50 1 52 (225169971958707 * 2^174) = true ∧
    pairCheck box7 Local.inputs[6] Leaves.leaf12_10 Leaves.leaf12_11 data6 base50 vector50 2 53 (225169971958707 * 2^174) = true ∧
    plainCheck box7 Local.inputs[6] Leaves.leaf12_12 data6 base50 vector50 3 (225169971958707 * 2^174) = true ∧
    plainCheck box7 Local.inputs[6] Leaves.leaf12_13 data6 base50 vector50 4 (225169971958707 * 2^174) = true :=
  ⟨remaining.1, firstTwo.1, firstTwo.2, remaining.2⟩

theorem allProducts : Products 50 data6 base50 vector50 120 :=
  checkedProducts input50 basis50 groupCorrect.1

theorem result51 : PositivePanel box7 Local.inputs[6] data6 Leaves.box07 51 :=
  paired (l := Leaves.leaf12_6) (u := Leaves.leaf12_7) (i := 0) (start := 50) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (splitCheck rawPeak50 matrixSize groupCorrect.2.1)

theorem result52 : PositivePanel box7 Local.inputs[6] data6 Leaves.box07 52 :=
  paired (l := Leaves.leaf12_8) (u := Leaves.leaf12_9) (i := 1) (start := 50) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (splitCheck rawPeak50 matrixSize groupCorrect.2.2.1)

theorem result53 : PositivePanel box7 Local.inputs[6] data6 Leaves.box07 53 :=
  paired (l := Leaves.leaf12_10) (u := Leaves.leaf12_11) (i := 2) (start := 50) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (splitCheck rawPeak50 matrixSize groupCorrect.2.2.2.1)

theorem result54 : PositivePanel box7 Local.inputs[6] data6 Leaves.box07 54 :=
  single (l := Leaves.leaf12_12) (i := 3) (start := 50) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak50 matrixSize groupCorrect.2.2.2.2.1)

theorem result55 : PositivePanel box7 Local.inputs[6] data6 Leaves.box07 55 :=
  single (l := Leaves.leaf12_13) (i := 4) (start := 50) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak50 matrixSize groupCorrect.2.2.2.2.2)

theorem block (u : Nat) (h : 50 < u) (hu : u ≤ 55) : PositivePanel box7 Local.inputs[6] data6 Leaves.box07 u := by
  have e : u = 51 ∨ u = 52 ∨ u = 53 ∨ u = 54 ∨ u = 55 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result51
  · exact result52
  · exact result53
  · exact result54
  · exact result55
#print axioms groupCorrect
#print axioms block
end Joint104.Control.Full7At50
