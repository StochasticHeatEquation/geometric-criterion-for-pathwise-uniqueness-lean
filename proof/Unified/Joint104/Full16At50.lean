import Unified.Joint104.FastOutput
import Unified.Joint104.RunningPeak
import Unified.Joint104.RawPeak50
import Unified.Joint104.PositiveData14
import Unified.Joint104.ControlInput50
import Unified.Joint104.BasisBlock50
import Unified.Joint104.Leaves16
import Unified.Joint104.Beta16At51
import Unified.Joint104.Beta16At52
import Unified.Joint104.Beta16At53
import Unified.Joint104.Beta16At54

namespace Joint104.Control.Full16At50
open Literal Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data14.param.low.length = box16.nx*box16.nb := by decide +kernel

theorem groupCorrect : checkProducts data14 base50 vector50 96 = true ∧
    ((candidate data14 base50 vector50 96 0 == Literal.Parameter.Beta16At51.values) = true ∧ configCharges data14 base50 vector50 96 Literal.Parameter.Beta16At51.cfg) ∧
    ((candidate data14 base50 vector50 96 1 == Literal.Parameter.Beta16At52.values) = true ∧ configCharges data14 base50 vector50 96 Literal.Parameter.Beta16At52.cfg) ∧
    ((candidate data14 base50 vector50 96 2 == Literal.Parameter.Beta16At53.values) = true ∧ configCharges data14 base50 vector50 96 Literal.Parameter.Beta16At53.cfg) ∧
    ((candidate data14 base50 vector50 96 3 == Literal.Parameter.Beta16At54.values) = true ∧ configCharges data14 base50 vector50 96 Literal.Parameter.Beta16At54.cfg) ∧
    plainCheck box16 Local.inputs[14] Leaves.leaf26_19 data14 base50 vector50 4 (225169971958707 * 2^174) = true := by
  simp only [plainCheck, blockConfig, configCharges, parameterCharge_eq rawPeak50, runCharge, runMaximum]
  decide +kernel

theorem allProducts : Products 50 data14 base50 vector50 96 :=
  checkedProducts input50 basis50 groupCorrect.1

theorem result51 : PositivePanel box16 Local.inputs[14] data14 Leaves.box16 51 :=
  splitPanel (l := Leaves.leaf26_11) (u := Leaves.leaf26_12) (xs := Literal.Parameter.Beta16At51.tensor)
    (i := 0) (start := 50) (by decide) (by decide) rfl allProducts (linkedCandidate matrixSize groupCorrect.2.1.1) groupCorrect.2.1.2 Literal.Parameter.Beta16At51.conversion
    (by decide) rfl rfl ⟨Literal.Parameter.Beta16At51.headerOK,Literal.Parameter.Beta16At51.generated,Literal.Parameter.Beta16At51.children⟩

theorem result52 : PositivePanel box16 Local.inputs[14] data14 Leaves.box16 52 :=
  splitPanel (l := Leaves.leaf26_13) (u := Leaves.leaf26_14) (xs := Literal.Parameter.Beta16At52.tensor)
    (i := 1) (start := 50) (by decide) (by decide) rfl allProducts (linkedCandidate matrixSize groupCorrect.2.2.1.1) groupCorrect.2.2.1.2 Literal.Parameter.Beta16At52.conversion
    (by decide) rfl rfl ⟨Literal.Parameter.Beta16At52.headerOK,Literal.Parameter.Beta16At52.generated,Literal.Parameter.Beta16At52.children⟩

theorem result53 : PositivePanel box16 Local.inputs[14] data14 Leaves.box16 53 :=
  splitPanel (l := Leaves.leaf26_15) (u := Leaves.leaf26_16) (xs := Literal.Parameter.Beta16At53.tensor)
    (i := 2) (start := 50) (by decide) (by decide) rfl allProducts (linkedCandidate matrixSize groupCorrect.2.2.2.1.1) groupCorrect.2.2.2.1.2 Literal.Parameter.Beta16At53.conversion
    (by decide) rfl rfl ⟨Literal.Parameter.Beta16At53.headerOK,Literal.Parameter.Beta16At53.generated,Literal.Parameter.Beta16At53.children⟩

theorem result54 : PositivePanel box16 Local.inputs[14] data14 Leaves.box16 54 :=
  splitPanel (l := Leaves.leaf26_17) (u := Leaves.leaf26_18) (xs := Literal.Parameter.Beta16At54.tensor)
    (i := 3) (start := 50) (by decide) (by decide) rfl allProducts (linkedCandidate matrixSize groupCorrect.2.2.2.2.1.1) groupCorrect.2.2.2.2.1.2 Literal.Parameter.Beta16At54.conversion
    (by decide) rfl rfl ⟨Literal.Parameter.Beta16At54.headerOK,Literal.Parameter.Beta16At54.generated,Literal.Parameter.Beta16At54.children⟩

theorem result55 : PositivePanel box16 Local.inputs[14] data14 Leaves.box16 55 :=
  single (l := Leaves.leaf26_19) (i := 4) (start := 50) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak50 matrixSize groupCorrect.2.2.2.2.2)

theorem block (u : Nat) (h : 50 < u) (hu : u ≤ 55) : PositivePanel box16 Local.inputs[14] data14 Leaves.box16 u := by
  have e : u = 51 ∨ u = 52 ∨ u = 53 ∨ u = 54 ∨ u = 55 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result51
  · exact result52
  · exact result53
  · exact result54
  · exact result55
#print axioms groupCorrect
#print axioms block
end Joint104.Control.Full16At50
