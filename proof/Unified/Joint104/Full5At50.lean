import Unified.Joint104.FastOutput
import Unified.Joint104.RunningPeak
import Unified.Joint104.Full5At50Out51
import Unified.Joint104.Beta5At52
import Unified.Joint104.Beta5At53

namespace Joint104.Control.Full5At50
open Literal Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem matrixSize : data4.param.low.length = box5.nx*box5.nb := by decide +kernel

theorem groupCorrect : ((candidate data4 base50 vector50 70 1 == Literal.Parameter.Beta5At52.values) = true ∧ configCharges data4 base50 vector50 70 Literal.Parameter.Beta5At52.cfg) ∧
    ((candidate data4 base50 vector50 70 2 == Literal.Parameter.Beta5At53.values) = true ∧ configCharges data4 base50 vector50 70 Literal.Parameter.Beta5At53.cfg) ∧
    plainCheck box5 Local.inputs[4] Leaves.leaf8_25 data4 base50 vector50 3 (225169971958707 * 2^174) = true ∧
    plainCheck box5 Local.inputs[4] Leaves.leaf8_26 data4 base50 vector50 4 (225169971958707 * 2^174) = true := by
  simp only [plainCheck, blockConfig, configCharges, parameterCharge_eq rawPeak50, runCharge, runMaximum]
  decide +kernel

theorem result52 : PositivePanel box5 Local.inputs[4] data4 Leaves.box05 52 :=
  splitPanel (l := Leaves.leaf8_21) (u := Leaves.leaf8_22) (xs := Literal.Parameter.Beta5At52.tensor)
    (i := 1) (start := 50) (by decide) (by decide) rfl allProducts (linkedCandidate matrixSize groupCorrect.1.1) groupCorrect.1.2 Literal.Parameter.Beta5At52.conversion
    (by decide) rfl rfl ⟨Literal.Parameter.Beta5At52.headerOK,Literal.Parameter.Beta5At52.generated,Literal.Parameter.Beta5At52.children⟩

theorem result53 : PositivePanel box5 Local.inputs[4] data4 Leaves.box05 53 :=
  splitPanel (l := Leaves.leaf8_23) (u := Leaves.leaf8_24) (xs := Literal.Parameter.Beta5At53.tensor)
    (i := 2) (start := 50) (by decide) (by decide) rfl allProducts (linkedCandidate matrixSize groupCorrect.2.1.1) groupCorrect.2.1.2 Literal.Parameter.Beta5At53.conversion
    (by decide) rfl rfl ⟨Literal.Parameter.Beta5At53.headerOK,Literal.Parameter.Beta5At53.generated,Literal.Parameter.Beta5At53.children⟩

theorem result54 : PositivePanel box5 Local.inputs[4] data4 Leaves.box05 54 :=
  single (l := Leaves.leaf8_25) (i := 3) (start := 50) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak50 matrixSize groupCorrect.2.2.1)

theorem result55 : PositivePanel box5 Local.inputs[4] data4 Leaves.box05 55 :=
  single (l := Leaves.leaf8_26) (i := 4) (start := 50) (by decide) (by decide) rfl allProducts
    (by decide) rfl rfl (directCheck rawPeak50 matrixSize groupCorrect.2.2.2)

theorem block (u : Nat) (h : 50 < u) (hu : u ≤ 55) : PositivePanel box5 Local.inputs[4] data4 Leaves.box05 u := by
  have e : u = 51 ∨ u = 52 ∨ u = 53 ∨ u = 54 ∨ u = 55 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact result51
  · exact result52
  · exact result53
  · exact result54
  · exact result55
#print axioms groupCorrect
#print axioms block
end Joint104.Control.Full5At50
