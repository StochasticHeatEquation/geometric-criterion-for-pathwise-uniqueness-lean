import Unified.Joint104.FastOutput
import Unified.Joint104.RunningPeak
import Unified.Joint104.RawPeak25
import Unified.Joint104.PositiveData14
import Unified.Joint104.ControlInput25
import Unified.Joint104.BasisBlock25
import Unified.Joint104.Leaves16

namespace Joint104.Control.Full16At25
open Literal Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data14.param.low.length = box16.nx*box16.nb := by decide +kernel

theorem groupCorrect : checkProducts data14 base25 vector25 96 = true ∧
    plainCheck box16 Local.inputs[14] Leaves.leaf25_16 data14 base25 vector25 0 (553294962305246 * 2^174) = true ∧
    plainCheck box16 Local.inputs[14] Leaves.leaf25_17 data14 base25 vector25 1 (553294962305246 * 2^174) = true ∧
    plainCheck box16 Local.inputs[14] Leaves.leaf25_18 data14 base25 vector25 2 (553294962305246 * 2^174) = true ∧
    plainCheck box16 Local.inputs[14] Leaves.leaf25_19 data14 base25 vector25 3 (553294962305246 * 2^174) = true ∧
    plainCheck box16 Local.inputs[14] Leaves.leaf25_20 data14 base25 vector25 4 (553294962305246 * 2^174) = true := by
  simp only [plainCheck, blockConfig, runCharge, runMaximum]
  decide +kernel

theorem allProducts : Products 25 data14 base25 vector25 96 :=
  checkedProducts input25 basis25 groupCorrect.1

theorem result26 : PositivePanel box16 Local.inputs[14] data14 Leaves.box16 26 :=
  single (l := Leaves.leaf25_16) (i := 0) (start := 25) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak25 matrixSize groupCorrect.2.1)

theorem result27 : PositivePanel box16 Local.inputs[14] data14 Leaves.box16 27 :=
  single (l := Leaves.leaf25_17) (i := 1) (start := 25) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak25 matrixSize groupCorrect.2.2.1)

theorem result28 : PositivePanel box16 Local.inputs[14] data14 Leaves.box16 28 :=
  single (l := Leaves.leaf25_18) (i := 2) (start := 25) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak25 matrixSize groupCorrect.2.2.2.1)

theorem result29 : PositivePanel box16 Local.inputs[14] data14 Leaves.box16 29 :=
  single (l := Leaves.leaf25_19) (i := 3) (start := 25) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak25 matrixSize groupCorrect.2.2.2.2.1)

theorem result30 : PositivePanel box16 Local.inputs[14] data14 Leaves.box16 30 :=
  single (l := Leaves.leaf25_20) (i := 4) (start := 25) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak25 matrixSize groupCorrect.2.2.2.2.2)

theorem block (u : Nat) (h : 25 < u) (hu : u ≤ 30) : PositivePanel box16 Local.inputs[14] data14 Leaves.box16 u := by
  have e : u = 26 ∨ u = 27 ∨ u = 28 ∨ u = 29 ∨ u = 30 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result26
  · exact result27
  · exact result28
  · exact result29
  · exact result30
#print axioms groupCorrect
#print axioms block
end Joint104.Control.Full16At25
