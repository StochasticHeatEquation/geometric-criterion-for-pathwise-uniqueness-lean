import Unified.Joint104.Knots180
import Unified.Joint104.Ranges01
import Unified.Joint104.ScanBasisJ180N11D20At0
import Unified.Joint104.ScanBasisJ180P13D20At0
import Unified.Joint104.ScanBasisJ180P5D2At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry156
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[28]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[28]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry156
namespace Joint104.Literal.AngularCompletion.Entry156
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180N11D20B0.xs ++ BasisJ180N11D20B32.xs ++ BasisJ180N11D20B64.xs ++ BasisJ180N11D20B96.xs ++ BasisJ180N11D20B128.xs ++ BasisJ180N11D20B160.xs ++ BasisJ180N11D20B192.xs ++ BasisJ180N11D20B224.xs ++ BasisJ180N11D20B256.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180N11D20B0.proved BasisJ180N11D20B32.proved) BasisJ180N11D20B64.proved) BasisJ180N11D20B96.proved) BasisJ180N11D20B128.proved) BasisJ180N11D20B160.proved) BasisJ180N11D20B192.proved) BasisJ180N11D20B224.proved) BasisJ180N11D20B256.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry156

namespace Joint104.Literal.AngularCompletion.Entry156
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(114288214292905021, 2770841717188368)]
def process := scan 0 224 57 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 224 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 224 := both.1
theorem last : terminal angle 224 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry156

namespace Joint104.Literal.AngularCompletion.Entry156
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
end Joint104.Literal.AngularCompletion.Entry156
namespace Joint104.Literal.AngularCompletion.Entry156
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 28 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry156

namespace Joint104.Literal.AngularCompletion.Entry157
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[29]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[29]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry157
namespace Joint104.Literal.AngularCompletion.Entry157
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180N11D20B0.xs ++ BasisJ180N11D20B32.xs ++ BasisJ180N11D20B64.xs ++ BasisJ180N11D20B96.xs ++ BasisJ180N11D20B128.xs ++ BasisJ180N11D20B160.xs ++ BasisJ180N11D20B192.xs ++ BasisJ180N11D20B224.xs ++ BasisJ180N11D20B256.xs ++ BasisJ180N11D20B288.xs ++ BasisJ180N11D20B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180N11D20B0.proved BasisJ180N11D20B32.proved) BasisJ180N11D20B64.proved) BasisJ180N11D20B96.proved) BasisJ180N11D20B128.proved) BasisJ180N11D20B160.proved) BasisJ180N11D20B192.proved) BasisJ180N11D20B224.proved) BasisJ180N11D20B256.proved) BasisJ180N11D20B288.proved) BasisJ180N11D20B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry157

namespace Joint104.Literal.AngularCompletion.Entry157
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(30125191648431381, 1521464923066016)]
def process := scan 0 228 55 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry157

namespace Joint104.Literal.AngularCompletion.Entry157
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
end Joint104.Literal.AngularCompletion.Entry157
namespace Joint104.Literal.AngularCompletion.Entry157
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 29 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry157

namespace Joint104.Literal.AngularCompletion.Entry158
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[30]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[30]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry158
namespace Joint104.Literal.AngularCompletion.Entry158
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180P13D20B0.xs ++ BasisJ180P13D20B32.xs ++ BasisJ180P13D20B64.xs ++ BasisJ180P13D20B96.xs ++ BasisJ180P13D20B128.xs ++ BasisJ180P13D20B160.xs ++ BasisJ180P13D20B192.xs ++ BasisJ180P13D20B224.xs ++ BasisJ180P13D20B256.xs ++ BasisJ180P13D20B288.xs ++ BasisJ180P13D20B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180P13D20B0.proved BasisJ180P13D20B32.proved) BasisJ180P13D20B64.proved) BasisJ180P13D20B96.proved) BasisJ180P13D20B128.proved) BasisJ180P13D20B160.proved) BasisJ180P13D20B192.proved) BasisJ180P13D20B224.proved) BasisJ180P13D20B256.proved) BasisJ180P13D20B288.proved) BasisJ180P13D20B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry158

namespace Joint104.Literal.AngularCompletion.Entry158
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(11794720406389522, 634322304730209)]
def process := scan 0 228 54 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry158

namespace Joint104.Literal.AngularCompletion.Entry158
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
end Joint104.Literal.AngularCompletion.Entry158
namespace Joint104.Literal.AngularCompletion.Entry158
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 30 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry158

namespace Joint104.Literal.AngularCompletion.Entry159
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[31]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[31]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry159
namespace Joint104.Literal.AngularCompletion.Entry159
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180P5D2B0.xs ++ BasisJ180P5D2B32.xs ++ BasisJ180P5D2B64.xs ++ BasisJ180P5D2B96.xs ++ BasisJ180P5D2B128.xs ++ BasisJ180P5D2B160.xs ++ BasisJ180P5D2B192.xs ++ BasisJ180P5D2B224.xs ++ BasisJ180P5D2B256.xs ++ BasisJ180P5D2B288.xs ++ BasisJ180P5D2B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180P5D2B0.proved BasisJ180P5D2B32.proved) BasisJ180P5D2B64.proved) BasisJ180P5D2B96.proved) BasisJ180P5D2B128.proved) BasisJ180P5D2B160.proved) BasisJ180P5D2B192.proved) BasisJ180P5D2B224.proved) BasisJ180P5D2B256.proved) BasisJ180P5D2B288.proved) BasisJ180P5D2B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry159

namespace Joint104.Literal.AngularCompletion.Entry159
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(16426006357601763, 3575826064792334)]
def process := scan 0 227 54 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry159

namespace Joint104.Literal.AngularCompletion.Entry159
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
end Joint104.Literal.AngularCompletion.Entry159
namespace Joint104.Literal.AngularCompletion.Entry159
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 31 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry159

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run156 : Run Joint104.Angular.Entries01 Angular.bounds01 28 4 :=
  (chain (chain (one Entry156.correct) (one Entry157.correct)) (chain (one Entry158.correct) (one Entry159.correct)))
#print axioms run156
end Joint104.Literal.AngularCompletion
