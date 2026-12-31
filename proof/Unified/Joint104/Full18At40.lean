import Unified.Joint104.FastOutput
import Unified.Joint104.RunningPeak
import Unified.Joint104.RawPeak40
import Unified.Joint104.PositiveData16
import Unified.Joint104.ControlInput40
import Unified.Joint104.BasisBlock40
import Unified.Joint104.Leaves18

namespace Joint104.Control.Full18At40
open Literal Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data16.param.low.length = box18.nx*box18.nb := by decide +kernel

theorem groupCorrect : checkProducts data16 base40 vector40 70 = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf29_21 data16 base40 vector40 0 (395077661021822 * 2^174) = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf29_22 data16 base40 vector40 1 (395077661021822 * 2^174) = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf29_23 data16 base40 vector40 2 (395077661021822 * 2^174) = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf29_24 data16 base40 vector40 3 (395077661021822 * 2^174) = true ∧
    plainCheck box18 Local.inputs[16] Leaves.leaf29_25 data16 base40 vector40 4 (395077661021822 * 2^174) = true := by
  simp only [plainCheck, blockConfig, runCharge, runMaximum]
  decide +kernel

theorem allProducts : Products 40 data16 base40 vector40 70 :=
  checkedProducts input40 basis40 groupCorrect.1

theorem result41 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 41 :=
  single (l := Leaves.leaf29_21) (i := 0) (start := 40) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak40 matrixSize groupCorrect.2.1)

theorem result42 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 42 :=
  single (l := Leaves.leaf29_22) (i := 1) (start := 40) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak40 matrixSize groupCorrect.2.2.1)

theorem result43 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 43 :=
  single (l := Leaves.leaf29_23) (i := 2) (start := 40) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak40 matrixSize groupCorrect.2.2.2.1)

theorem result44 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 44 :=
  single (l := Leaves.leaf29_24) (i := 3) (start := 40) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak40 matrixSize groupCorrect.2.2.2.2.1)

theorem result45 : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 45 :=
  single (l := Leaves.leaf29_25) (i := 4) (start := 40) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak40 matrixSize groupCorrect.2.2.2.2.2)

theorem block (u : Nat) (h : 40 < u) (hu : u ≤ 45) : PositivePanel box18 Local.inputs[16] data16 Leaves.box18 u := by
  have e : u = 41 ∨ u = 42 ∨ u = 43 ∨ u = 44 ∨ u = 45 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result41
  · exact result42
  · exact result43
  · exact result44
  · exact result45
#print axioms groupCorrect
#print axioms block
end Joint104.Control.Full18At40
