import Unified.Joint104.FastOutput
import Unified.Joint104.RunningPeak
import Unified.Joint104.RawPeak30
import Unified.Joint104.PositiveData03
import Unified.Joint104.ControlInput30
import Unified.Joint104.BasisBlock30
import Unified.Joint104.Leaves04

namespace Joint104.Control.Full4At30
open Literal Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data3.param.low.length = box4.nx*box4.nb := by decide +kernel

theorem groupCorrect : checkProducts data3 base30 vector30 63 = true ∧
    plainCheck box4 Local.inputs[3] Leaves.leaf6_7 data3 base30 vector30 0 (549705048307307 * 2^174) = true ∧
    plainCheck box4 Local.inputs[3] Leaves.leaf6_8 data3 base30 vector30 1 (549705048307307 * 2^174) = true ∧
    plainCheck box4 Local.inputs[3] Leaves.leaf6_9 data3 base30 vector30 2 (549705048307307 * 2^174) = true ∧
    plainCheck box4 Local.inputs[3] Leaves.leaf6_10 data3 base30 vector30 3 (549705048307307 * 2^174) = true ∧
    plainCheck box4 Local.inputs[3] Leaves.leaf6_11 data3 base30 vector30 4 (549705048307307 * 2^174) = true := by
  simp only [plainCheck, blockConfig, runCharge, runMaximum]
  decide +kernel

theorem allProducts : Products 30 data3 base30 vector30 63 :=
  checkedProducts input30 basis30 groupCorrect.1

theorem result31 : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 31 :=
  single (l := Leaves.leaf6_7) (i := 0) (start := 30) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak30 matrixSize groupCorrect.2.1)

theorem result32 : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 32 :=
  single (l := Leaves.leaf6_8) (i := 1) (start := 30) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak30 matrixSize groupCorrect.2.2.1)

theorem result33 : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 33 :=
  single (l := Leaves.leaf6_9) (i := 2) (start := 30) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak30 matrixSize groupCorrect.2.2.2.1)

theorem result34 : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 34 :=
  single (l := Leaves.leaf6_10) (i := 3) (start := 30) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak30 matrixSize groupCorrect.2.2.2.2.1)

theorem result35 : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 35 :=
  single (l := Leaves.leaf6_11) (i := 4) (start := 30) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak30 matrixSize groupCorrect.2.2.2.2.2)

theorem block (u : Nat) (h : 30 < u) (hu : u ≤ 35) : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 u := by
  have e : u = 31 ∨ u = 32 ∨ u = 33 ∨ u = 34 ∨ u = 35 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result31
  · exact result32
  · exact result33
  · exact result34
  · exact result35
#print axioms groupCorrect
#print axioms block
end Joint104.Control.Full4At30
