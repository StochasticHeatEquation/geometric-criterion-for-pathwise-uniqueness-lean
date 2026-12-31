import Unified.Joint104.FastOutput
import Unified.Joint104.RunningPeak
import Unified.Joint104.RawPeak25
import Unified.Joint104.PositiveData16
import Unified.Joint104.ControlInput25
import Unified.Joint104.BasisBlock25
import Unified.Joint104.Leaves18

namespace Joint104.Control.Full18At25
open Literal Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data16.param.low.length = box18.nx*box18.nb := by decide +kernel

theorem groupCorrect : checkProducts data16 base25 vector25 70 = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf29_6 data16 base25 vector25 0 (553294962305246 * 2^174) = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf29_7 data16 base25 vector25 1 (553294962305246 * 2^174) = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf29_8 data16 base25 vector25 2 (553294962305246 * 2^174) = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf29_9 data16 base25 vector25 3 (553294962305246 * 2^174) = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf29_10 data16 base25 vector25 4 (553294962305246 * 2^174) = true := by
  simp only [plainCheck, blockConfig, runCharge, runMaximum]
  decide +kernel

theorem allProducts : Products 25 data16 base25 vector25 70 :=
  checkedProducts input25 basis25 groupCorrect.1

theorem result26 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 26 :=
  single (l := Leaves.leaf29_6) (i := 0) (start := 25) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak25 matrixSize groupCorrect.2.1)

theorem result27 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 27 :=
  single (l := Leaves.leaf29_7) (i := 1) (start := 25) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak25 matrixSize groupCorrect.2.2.1)

theorem result28 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 28 :=
  single (l := Leaves.leaf29_8) (i := 2) (start := 25) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak25 matrixSize groupCorrect.2.2.2.1)

theorem result29 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 29 :=
  single (l := Leaves.leaf29_9) (i := 3) (start := 25) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak25 matrixSize groupCorrect.2.2.2.2.1)

theorem result30 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 30 :=
  single (l := Leaves.leaf29_10) (i := 4) (start := 25) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak25 matrixSize groupCorrect.2.2.2.2.2)

theorem block (u : Nat) (h : 25 < u) (hu : u ≤ 30) : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 u := by
  have e : u = 26 ∨ u = 27 ∨ u = 28 ∨ u = 29 ∨ u = 30 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result26
  · exact result27
  · exact result28
  · exact result29
  · exact result30
#print axioms groupCorrect
#print axioms block
end Joint104.Control.Full18At25
