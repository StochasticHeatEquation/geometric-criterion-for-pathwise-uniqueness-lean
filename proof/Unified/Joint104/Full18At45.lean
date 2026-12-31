import Unified.Joint104.FastOutput
import Unified.Joint104.RunningPeak
import Unified.Joint104.RawPeak45
import Unified.Joint104.PositiveData16
import Unified.Joint104.ControlInput45
import Unified.Joint104.BasisBlock45
import Unified.Joint104.Leaves18

namespace Joint104.Control.Full18At45
open Literal Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data16.param.low.length = box18.nx*box18.nb := by decide +kernel

theorem groupCorrect : checkProducts data16 base45 vector45 70 = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf29_26 data16 base45 vector45 0 (129191808713138 * 2^174) = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf29_27 data16 base45 vector45 1 (129191808713138 * 2^174) = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf29_28 data16 base45 vector45 2 (129191808713138 * 2^174) = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf29_29 data16 base45 vector45 3 (129191808713138 * 2^174) = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf29_30 data16 base45 vector45 4 (129191808713138 * 2^174) = true := by
  simp only [plainCheck, blockConfig, runCharge, runMaximum]
  decide +kernel

theorem allProducts : Products 45 data16 base45 vector45 70 :=
  checkedProducts input45 basis45 groupCorrect.1

theorem result46 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 46 :=
  single (l := Leaves.leaf29_26) (i := 0) (start := 45) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak45 matrixSize groupCorrect.2.1)

theorem result47 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 47 :=
  single (l := Leaves.leaf29_27) (i := 1) (start := 45) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak45 matrixSize groupCorrect.2.2.1)

theorem result48 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 48 :=
  single (l := Leaves.leaf29_28) (i := 2) (start := 45) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak45 matrixSize groupCorrect.2.2.2.1)

theorem result49 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 49 :=
  single (l := Leaves.leaf29_29) (i := 3) (start := 45) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak45 matrixSize groupCorrect.2.2.2.2.1)

theorem result50 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 50 :=
  single (l := Leaves.leaf29_30) (i := 4) (start := 45) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak45 matrixSize groupCorrect.2.2.2.2.2)

theorem block (u : Nat) (h : 45 < u) (hu : u ≤ 50) : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 u := by
  have e : u = 46 ∨ u = 47 ∨ u = 48 ∨ u = 49 ∨ u = 50 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result46
  · exact result47
  · exact result48
  · exact result49
  · exact result50
#print axioms groupCorrect
#print axioms block
end Joint104.Control.Full18At45
