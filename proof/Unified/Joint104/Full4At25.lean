import Unified.Joint104.FastOutput
import Unified.Joint104.RunningPeak
import Unified.Joint104.RawPeak25
import Unified.Joint104.PositiveData03
import Unified.Joint104.ControlInput25
import Unified.Joint104.BasisBlock25
import Unified.Joint104.Leaves04

namespace Joint104.Control.Full4At25
open Literal Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data3.param.low.length = box4.nx*box4.nb := by decide +kernel

theorem groupCorrect : checkProducts data3 base25 vector25 63 = true ∧
    plainCheck box4 Local.inputs[3] Leaves.leaf6_2 data3 base25 vector25 0 (553294962305246 * 2^174) = true ∧
    plainCheck box4 Local.inputs[3] Leaves.leaf6_3 data3 base25 vector25 1 (553294962305246 * 2^174) = true ∧
    plainCheck box4 Local.inputs[3] Leaves.leaf6_4 data3 base25 vector25 2 (553294962305246 * 2^174) = true ∧
    plainCheck box4 Local.inputs[3] Leaves.leaf6_5 data3 base25 vector25 3 (553294962305246 * 2^174) = true ∧
    plainCheck box4 Local.inputs[3] Leaves.leaf6_6 data3 base25 vector25 4 (553294962305246 * 2^174) = true := by
  simp only [plainCheck, blockConfig, runCharge, runMaximum]
  decide +kernel

theorem allProducts : Products 25 data3 base25 vector25 63 :=
  checkedProducts input25 basis25 groupCorrect.1

theorem result26 : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 26 :=
  single (l := Leaves.leaf6_2) (i := 0) (start := 25) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak25 matrixSize groupCorrect.2.1)

theorem result27 : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 27 :=
  single (l := Leaves.leaf6_3) (i := 1) (start := 25) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak25 matrixSize groupCorrect.2.2.1)

theorem result28 : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 28 :=
  single (l := Leaves.leaf6_4) (i := 2) (start := 25) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak25 matrixSize groupCorrect.2.2.2.1)

theorem result29 : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 29 :=
  single (l := Leaves.leaf6_5) (i := 3) (start := 25) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak25 matrixSize groupCorrect.2.2.2.2.1)

theorem result30 : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 30 :=
  single (l := Leaves.leaf6_6) (i := 4) (start := 25) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak25 matrixSize groupCorrect.2.2.2.2.2)

theorem block (u : Nat) (h : 25 < u) (hu : u ≤ 30) : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 u := by
  have e : u = 26 ∨ u = 27 ∨ u = 28 ∨ u = 29 ∨ u = 30 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result26
  · exact result27
  · exact result28
  · exact result29
  · exact result30
#print axioms groupCorrect
#print axioms block
end Joint104.Control.Full4At25
