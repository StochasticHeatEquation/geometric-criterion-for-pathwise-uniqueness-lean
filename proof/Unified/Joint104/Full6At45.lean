import Unified.Joint104.FastOutput
import Unified.Joint104.RunningPeak
import Unified.Joint104.RawPeak45
import Unified.Joint104.PositiveData05
import Unified.Joint104.ControlInput45
import Unified.Joint104.BasisBlock45
import Unified.Joint104.Leaves06

namespace Joint104.Control.Full6At45
open Literal Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data5.param.low.length = box6.nx*box6.nb := by decide +kernel

theorem groupCorrect : checkProducts data5 base45 vector45 63 = true ∧
    plainCheck box6 Local.inputs[5] Leaves.leaf10_9 data5 base45 vector45 0 (129191808713138 * 2^174) = true ∧
    plainCheck box6 Local.inputs[5] Leaves.leaf10_10 data5 base45 vector45 1 (129191808713138 * 2^174) = true ∧
    plainCheck box6 Local.inputs[5] Leaves.leaf10_11 data5 base45 vector45 2 (129191808713138 * 2^174) = true ∧
    plainCheck box6 Local.inputs[5] Leaves.leaf10_12 data5 base45 vector45 3 (129191808713138 * 2^174) = true ∧
    plainCheck box6 Local.inputs[5] Leaves.leaf10_13 data5 base45 vector45 4 (129191808713138 * 2^174) = true := by
  simp only [plainCheck, blockConfig, runCharge, runMaximum]
  decide +kernel

theorem allProducts : Products 45 data5 base45 vector45 63 :=
  checkedProducts input45 basis45 groupCorrect.1

theorem result46 : PositivePanel box6 Local.inputs[5] data5 Leaves.box06 46 :=
  single (l := Leaves.leaf10_9) (i := 0) (start := 45) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak45 matrixSize groupCorrect.2.1)

theorem result47 : PositivePanel box6 Local.inputs[5] data5 Leaves.box06 47 :=
  single (l := Leaves.leaf10_10) (i := 1) (start := 45) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak45 matrixSize groupCorrect.2.2.1)

theorem result48 : PositivePanel box6 Local.inputs[5] data5 Leaves.box06 48 :=
  single (l := Leaves.leaf10_11) (i := 2) (start := 45) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak45 matrixSize groupCorrect.2.2.2.1)

theorem result49 : PositivePanel box6 Local.inputs[5] data5 Leaves.box06 49 :=
  single (l := Leaves.leaf10_12) (i := 3) (start := 45) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak45 matrixSize groupCorrect.2.2.2.2.1)

theorem result50 : PositivePanel box6 Local.inputs[5] data5 Leaves.box06 50 :=
  single (l := Leaves.leaf10_13) (i := 4) (start := 45) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak45 matrixSize groupCorrect.2.2.2.2.2)

theorem block (u : Nat) (h : 45 < u) (hu : u ≤ 50) : PositivePanel box6 Local.inputs[5] data5 Leaves.box06 u := by
  have e : u = 46 ∨ u = 47 ∨ u = 48 ∨ u = 49 ∨ u = 50 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result46
  · exact result47
  · exact result48
  · exact result49
  · exact result50
#print axioms groupCorrect
#print axioms block
end Joint104.Control.Full6At45
