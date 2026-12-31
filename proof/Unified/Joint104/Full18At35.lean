import Unified.Joint104.FastOutput
import Unified.Joint104.RunningPeak
import Unified.Joint104.RawPeak35
import Unified.Joint104.PositiveData16
import Unified.Joint104.ControlInput35
import Unified.Joint104.BasisBlock35
import Unified.Joint104.Leaves18

namespace Joint104.Control.Full18At35
open Literal Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data16.param.low.length = box18.nx*box18.nb := by decide +kernel

theorem groupCorrect : checkProducts data16 base35 vector35 70 = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf29_16 data16 base35 vector35 0 (525496900235811 * 2^174) = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf29_17 data16 base35 vector35 1 (525496900235811 * 2^174) = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf29_18 data16 base35 vector35 2 (525496900235811 * 2^174) = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf29_19 data16 base35 vector35 3 (525496900235811 * 2^174) = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf29_20 data16 base35 vector35 4 (525496900235811 * 2^174) = true := by
  simp only [plainCheck, blockConfig, runCharge, runMaximum]
  decide +kernel

theorem allProducts : Products 35 data16 base35 vector35 70 :=
  checkedProducts input35 basis35 groupCorrect.1

theorem result36 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 36 :=
  single (l := Leaves.leaf29_16) (i := 0) (start := 35) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak35 matrixSize groupCorrect.2.1)

theorem result37 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 37 :=
  single (l := Leaves.leaf29_17) (i := 1) (start := 35) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak35 matrixSize groupCorrect.2.2.1)

theorem result38 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 38 :=
  single (l := Leaves.leaf29_18) (i := 2) (start := 35) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak35 matrixSize groupCorrect.2.2.2.1)

theorem result39 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 39 :=
  single (l := Leaves.leaf29_19) (i := 3) (start := 35) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak35 matrixSize groupCorrect.2.2.2.2.1)

theorem result40 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 40 :=
  single (l := Leaves.leaf29_20) (i := 4) (start := 35) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak35 matrixSize groupCorrect.2.2.2.2.2)

theorem block (u : Nat) (h : 35 < u) (hu : u ≤ 40) : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 u := by
  have e : u = 36 ∨ u = 37 ∨ u = 38 ∨ u = 39 ∨ u = 40 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result36
  · exact result37
  · exact result38
  · exact result39
  · exact result40
#print axioms groupCorrect
#print axioms block
end Joint104.Control.Full18At35
