import Unified.Joint104.FastOutput
import Unified.Joint104.RunningPeak
import Unified.Joint104.RawPeak45
import Unified.Joint104.PositiveData14
import Unified.Joint104.ControlInput45
import Unified.Joint104.BasisBlock45
import Unified.Joint104.Leaves16
import Unified.Joint104.Beta16At49
import Unified.Joint104.Beta16At50

namespace Joint104.Control.Full16At45
open Literal Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data14.param.low.length = box16.nx*box16.nb := by decide +kernel

theorem groupCorrect : checkProducts data14 base45 vector45 96 = true ∧
    plainCheck box16 Local.inputs[14] Leaves.leaf26_4 data14 base45 vector45 0 (129191808713138 * 2^174) = true ∧
    plainCheck box16 Local.inputs[14] Leaves.leaf26_5 data14 base45 vector45 1 (129191808713138 * 2^174) = true ∧
    plainCheck box16 Local.inputs[14] Leaves.leaf26_6 data14 base45 vector45 2 (129191808713138 * 2^174) = true ∧
    ((candidate data14 base45 vector45 96 3 == Literal.Parameter.Beta16At49.values) = true ∧ configCharges data14 base45 vector45 96 Literal.Parameter.Beta16At49.cfg) ∧
    ((candidate data14 base45 vector45 96 4 == Literal.Parameter.Beta16At50.values) = true ∧ configCharges data14 base45 vector45 96 Literal.Parameter.Beta16At50.cfg) := by
  simp only [plainCheck, blockConfig, configCharges, parameterCharge_eq rawPeak45, runCharge, runMaximum]
  decide +kernel

theorem allProducts : Products 45 data14 base45 vector45 96 :=
  checkedProducts input45 basis45 groupCorrect.1

theorem result46 : PositivePanel box16 Local.inputs[14] data14 Leaves.box16 46 :=
  single (l := Leaves.leaf26_4) (i := 0) (start := 45) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak45 matrixSize groupCorrect.2.1)

theorem result47 : PositivePanel box16 Local.inputs[14] data14 Leaves.box16 47 :=
  single (l := Leaves.leaf26_5) (i := 1) (start := 45) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak45 matrixSize groupCorrect.2.2.1)

theorem result48 : PositivePanel box16 Local.inputs[14] data14 Leaves.box16 48 :=
  single (l := Leaves.leaf26_6) (i := 2) (start := 45) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak45 matrixSize groupCorrect.2.2.2.1)

theorem result49 : PositivePanel box16 Local.inputs[14] data14 Leaves.box16 49 :=
  splitPanel (l := Leaves.leaf26_7) (u := Leaves.leaf26_8) (xs := Literal.Parameter.Beta16At49.tensor)
    (i := 3) (start := 45) (by decide) (by decide) rfl allProducts (linkedCandidate matrixSize groupCorrect.2.2.2.2.1.1) groupCorrect.2.2.2.2.1.2 Literal.Parameter.Beta16At49.conversion
    (by decide) rfl rfl ⟨Literal.Parameter.Beta16At49.headerOK,Literal.Parameter.Beta16At49.generated,Literal.Parameter.Beta16At49.children⟩

theorem result50 : PositivePanel box16 Local.inputs[14] data14 Leaves.box16 50 :=
  splitPanel (l := Leaves.leaf26_9) (u := Leaves.leaf26_10) (xs := Literal.Parameter.Beta16At50.tensor)
    (i := 4) (start := 45) (by decide) (by decide) rfl allProducts (linkedCandidate matrixSize groupCorrect.2.2.2.2.2.1) groupCorrect.2.2.2.2.2.2 Literal.Parameter.Beta16At50.conversion
    (by decide) rfl rfl ⟨Literal.Parameter.Beta16At50.headerOK,Literal.Parameter.Beta16At50.generated,Literal.Parameter.Beta16At50.children⟩

theorem block (u : Nat) (h : 45 < u) (hu : u ≤ 50) : PositivePanel box16 Local.inputs[14] data14 Leaves.box16 u := by
  have e : u = 46 ∨ u = 47 ∨ u = 48 ∨ u = 49 ∨ u = 50 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result46
  · exact result47
  · exact result48
  · exact result49
  · exact result50
#print axioms groupCorrect
#print axioms block
end Joint104.Control.Full16At45
