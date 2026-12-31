import Unified.Joint104.FastOutput
import Unified.Joint104.RunningPeak
import Unified.Joint104.RawPeak15
import Unified.Joint104.PositiveData05
import Unified.Joint104.ControlInput15
import Unified.Joint104.BasisBlock15
import Unified.Joint104.Leaves06

namespace Joint104.Control.Full6At15
open Literal Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data5.param.low.length = box6.nx*box6.nb := by decide +kernel

theorem groupCorrect : checkProducts data5 base15 vector15 63 = true ∧
    plainCheck box6 Local.inputs[5] Leaves.leaf9_11 data5 base15 vector15 0 (553854285026385 * 2^174) = true ∧
    plainCheck box6 Local.inputs[5] Leaves.leaf9_12 data5 base15 vector15 1 (553854285026385 * 2^174) = true ∧
    plainCheck box6 Local.inputs[5] Leaves.leaf9_13 data5 base15 vector15 2 (553854285026385 * 2^174) = true ∧
    plainCheck box6 Local.inputs[5] Leaves.leaf9_14 data5 base15 vector15 3 (553854285026385 * 2^174) = true ∧
    plainCheck box6 Local.inputs[5] Leaves.leaf9_15 data5 base15 vector15 4 (553854285026385 * 2^174) = true := by
  simp only [plainCheck, blockConfig, runCharge, runMaximum]
  decide +kernel

theorem allProducts : Products 15 data5 base15 vector15 63 :=
  checkedProducts input15 basis15 groupCorrect.1

theorem result16 : PositivePanel box6 Local.inputs[5] data5 Leaves.box06 16 :=
  single (l := Leaves.leaf9_11) (i := 0) (start := 15) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak15 matrixSize groupCorrect.2.1)

theorem result17 : PositivePanel box6 Local.inputs[5] data5 Leaves.box06 17 :=
  single (l := Leaves.leaf9_12) (i := 1) (start := 15) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak15 matrixSize groupCorrect.2.2.1)

theorem result18 : PositivePanel box6 Local.inputs[5] data5 Leaves.box06 18 :=
  single (l := Leaves.leaf9_13) (i := 2) (start := 15) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak15 matrixSize groupCorrect.2.2.2.1)

theorem result19 : PositivePanel box6 Local.inputs[5] data5 Leaves.box06 19 :=
  single (l := Leaves.leaf9_14) (i := 3) (start := 15) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak15 matrixSize groupCorrect.2.2.2.2.1)

theorem result20 : PositivePanel box6 Local.inputs[5] data5 Leaves.box06 20 :=
  single (l := Leaves.leaf9_15) (i := 4) (start := 15) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak15 matrixSize groupCorrect.2.2.2.2.2)

theorem block (u : Nat) (h : 15 < u) (hu : u ≤ 20) : PositivePanel box6 Local.inputs[5] data5 Leaves.box06 u := by
  have e : u = 16 ∨ u = 17 ∨ u = 18 ∨ u = 19 ∨ u = 20 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result16
  · exact result17
  · exact result18
  · exact result19
  · exact result20
#print axioms groupCorrect
#print axioms block
end Joint104.Control.Full6At15
