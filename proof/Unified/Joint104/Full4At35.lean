import Unified.Joint104.FastOutput
import Unified.Joint104.RunningPeak
import Unified.Joint104.RawPeak35
import Unified.Joint104.PositiveData03
import Unified.Joint104.ControlInput35
import Unified.Joint104.BasisBlock35
import Unified.Joint104.Leaves04

namespace Joint104.Control.Full4At35
open Literal Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data3.param.low.length = box4.nx*box4.nb := by decide +kernel

theorem groupCorrect : checkProducts data3 base35 vector35 63 = true ∧
    plainCheck box4 Local.inputs[3] Leaves.leaf6_12 data3 base35 vector35 0 (525496900235811 * 2^174) = true ∧
    plainCheck box4 Local.inputs[3] Leaves.leaf6_13 data3 base35 vector35 1 (525496900235811 * 2^174) = true ∧
    plainCheck box4 Local.inputs[3] Leaves.leaf6_14 data3 base35 vector35 2 (525496900235811 * 2^174) = true ∧
    plainCheck box4 Local.inputs[3] Leaves.leaf6_15 data3 base35 vector35 3 (525496900235811 * 2^174) = true ∧
    plainCheck box4 Local.inputs[3] Leaves.leaf6_16 data3 base35 vector35 4 (525496900235811 * 2^174) = true := by
  simp only [plainCheck, blockConfig, runCharge, runMaximum]
  decide +kernel

theorem allProducts : Products 35 data3 base35 vector35 63 :=
  checkedProducts input35 basis35 groupCorrect.1

theorem result36 : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 36 :=
  single (l := Leaves.leaf6_12) (i := 0) (start := 35) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak35 matrixSize groupCorrect.2.1)

theorem result37 : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 37 :=
  single (l := Leaves.leaf6_13) (i := 1) (start := 35) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak35 matrixSize groupCorrect.2.2.1)

theorem result38 : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 38 :=
  single (l := Leaves.leaf6_14) (i := 2) (start := 35) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak35 matrixSize groupCorrect.2.2.2.1)

theorem result39 : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 39 :=
  single (l := Leaves.leaf6_15) (i := 3) (start := 35) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak35 matrixSize groupCorrect.2.2.2.2.1)

theorem result40 : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 40 :=
  single (l := Leaves.leaf6_16) (i := 4) (start := 35) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak35 matrixSize groupCorrect.2.2.2.2.2)

theorem block (u : Nat) (h : 35 < u) (hu : u ≤ 40) : PositivePanel box4 Local.inputs[3] data3 Leaves.box04 u := by
  have e : u = 36 ∨ u = 37 ∨ u = 38 ∨ u = 39 ∨ u = 40 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result36
  · exact result37
  · exact result38
  · exact result39
  · exact result40
#print axioms groupCorrect
#print axioms block
end Joint104.Control.Full4At35
