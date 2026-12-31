import Unified.Joint104.Knots180
import Unified.Joint104.Ranges01
import Unified.Joint104.ScanBasisJ180N11D20At0
import Unified.Joint104.ScanBasisJ180P13D20At0
import Unified.Joint104.ScanBasisJ180P5D2At0
import Unified.Joint104.ScanBasisJ180P9D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry152
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[24]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[24]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry152
namespace Joint104.Literal.AngularCompletion.Entry152
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180P13D20B0.xs ++ BasisJ180P13D20B32.xs ++ BasisJ180P13D20B64.xs ++ BasisJ180P13D20B96.xs ++ BasisJ180P13D20B128.xs ++ BasisJ180P13D20B160.xs ++ BasisJ180P13D20B192.xs ++ BasisJ180P13D20B224.xs ++ BasisJ180P13D20B256.xs ++ BasisJ180P13D20B288.xs ++ BasisJ180P13D20B320.xs ++ BasisJ180P13D20B352.xs ++ BasisJ180P13D20B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180P13D20B0.proved BasisJ180P13D20B32.proved) BasisJ180P13D20B64.proved) BasisJ180P13D20B96.proved) BasisJ180P13D20B128.proved) BasisJ180P13D20B160.proved) BasisJ180P13D20B192.proved) BasisJ180P13D20B224.proved) BasisJ180P13D20B256.proved) BasisJ180P13D20B288.proved) BasisJ180P13D20B320.proved) BasisJ180P13D20B352.proved) BasisJ180P13D20B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry152

namespace Joint104.Literal.AngularCompletion.Entry152
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(7545657532151852, 2536147731814205)]
def process := scan 0 229 53 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 53 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry152

namespace Joint104.Literal.AngularCompletion.Entry152
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid180.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots180,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid180.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry152
namespace Joint104.Literal.AngularCompletion.Entry152
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 24 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry152

namespace Joint104.Literal.AngularCompletion.Entry153
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[25]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[25]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry153
namespace Joint104.Literal.AngularCompletion.Entry153
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180P5D2B0.xs ++ BasisJ180P5D2B32.xs ++ BasisJ180P5D2B64.xs ++ BasisJ180P5D2B96.xs ++ BasisJ180P5D2B128.xs ++ BasisJ180P5D2B160.xs ++ BasisJ180P5D2B192.xs ++ BasisJ180P5D2B224.xs ++ BasisJ180P5D2B256.xs ++ BasisJ180P5D2B288.xs ++ BasisJ180P5D2B320.xs ++ BasisJ180P5D2B352.xs ++ BasisJ180P5D2B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180P5D2B0.proved BasisJ180P5D2B32.proved) BasisJ180P5D2B64.proved) BasisJ180P5D2B96.proved) BasisJ180P5D2B128.proved) BasisJ180P5D2B160.proved) BasisJ180P5D2B192.proved) BasisJ180P5D2B224.proved) BasisJ180P5D2B256.proved) BasisJ180P5D2B288.proved) BasisJ180P5D2B320.proved) BasisJ180P5D2B352.proved) BasisJ180P5D2B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry153

namespace Joint104.Literal.AngularCompletion.Entry153
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(6128122096820792, 430344026205969)]
def process := scan 0 229 53 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 53 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry153

namespace Joint104.Literal.AngularCompletion.Entry153
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid180.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots180,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid180.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry153
namespace Joint104.Literal.AngularCompletion.Entry153
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 25 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry153

namespace Joint104.Literal.AngularCompletion.Entry154
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[26]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[26]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry154
namespace Joint104.Literal.AngularCompletion.Entry154
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180P9D1B0.xs ++ BasisJ180P9D1B32.xs ++ BasisJ180P9D1B64.xs ++ BasisJ180P9D1B96.xs ++ BasisJ180P9D1B128.xs ++ BasisJ180P9D1B160.xs ++ BasisJ180P9D1B192.xs ++ BasisJ180P9D1B224.xs ++ BasisJ180P9D1B256.xs ++ BasisJ180P9D1B288.xs ++ BasisJ180P9D1B320.xs ++ BasisJ180P9D1B352.xs ++ BasisJ180P9D1B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180P9D1B0.proved BasisJ180P9D1B32.proved) BasisJ180P9D1B64.proved) BasisJ180P9D1B96.proved) BasisJ180P9D1B128.proved) BasisJ180P9D1B160.proved) BasisJ180P9D1B192.proved) BasisJ180P9D1B224.proved) BasisJ180P9D1B256.proved) BasisJ180P9D1B288.proved) BasisJ180P9D1B320.proved) BasisJ180P9D1B352.proved) BasisJ180P9D1B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry154

namespace Joint104.Literal.AngularCompletion.Entry154
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(4039919712411221, 1938348833128738)]
def process := scan 0 229 52 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 52 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry154

namespace Joint104.Literal.AngularCompletion.Entry154
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid180.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots180,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid180.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry154
namespace Joint104.Literal.AngularCompletion.Entry154
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 26 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry154

namespace Joint104.Literal.AngularCompletion.Entry155
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[27]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[27]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry155
namespace Joint104.Literal.AngularCompletion.Entry155
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180N11D20B0.xs ++ BasisJ180N11D20B32.xs ++ BasisJ180N11D20B64.xs ++ BasisJ180N11D20B96.xs ++ BasisJ180N11D20B128.xs ++ BasisJ180N11D20B160.xs ++ BasisJ180N11D20B192.xs ++ BasisJ180N11D20B224.xs ++ BasisJ180N11D20B256.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180N11D20B0.proved BasisJ180N11D20B32.proved) BasisJ180N11D20B64.proved) BasisJ180N11D20B96.proved) BasisJ180N11D20B128.proved) BasisJ180N11D20B160.proved) BasisJ180N11D20B192.proved) BasisJ180N11D20B224.proved) BasisJ180N11D20B256.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry155

namespace Joint104.Literal.AngularCompletion.Entry155
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(141765375249206496, 5175259898223337)]
def process := scan 0 225 57 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry155

namespace Joint104.Literal.AngularCompletion.Entry155
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid180.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots180,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid180.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry155
namespace Joint104.Literal.AngularCompletion.Entry155
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 27 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry155

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run152 : Run Joint104.Angular.Entries01 Angular.bounds01 24 4 :=
  (chain (chain (one Entry152.correct) (one Entry153.correct)) (chain (one Entry154.correct) (one Entry155.correct)))
#print axioms run152
end Joint104.Literal.AngularCompletion
