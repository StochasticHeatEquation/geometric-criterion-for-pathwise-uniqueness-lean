import Unified.Joint104.Knots180
import Unified.Joint104.Ranges01
import Unified.Joint104.ScanBasisJ180N11D20At0
import Unified.Joint104.ScanBasisJ180P13D20At0
import Unified.Joint104.ScanBasisJ180P9D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry144
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[16]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[16]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry144
namespace Joint104.Literal.AngularCompletion.Entry144
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180N11D20B0.xs ++ BasisJ180N11D20B32.xs ++ BasisJ180N11D20B64.xs ++ BasisJ180N11D20B96.xs ++ BasisJ180N11D20B128.xs ++ BasisJ180N11D20B160.xs ++ BasisJ180N11D20B192.xs ++ BasisJ180N11D20B224.xs ++ BasisJ180N11D20B256.xs ++ BasisJ180N11D20B288.xs ++ BasisJ180N11D20B320.xs ++ BasisJ180N11D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180N11D20B0.proved BasisJ180N11D20B32.proved) BasisJ180N11D20B64.proved) BasisJ180N11D20B96.proved) BasisJ180N11D20B128.proved) BasisJ180N11D20B160.proved) BasisJ180N11D20B192.proved) BasisJ180N11D20B224.proved) BasisJ180N11D20B256.proved) BasisJ180N11D20B288.proved) BasisJ180N11D20B320.proved) BasisJ180N11D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry144

namespace Joint104.Literal.AngularCompletion.Entry144
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(83805187098911189, 152164886741744)]
def process := scan 0 226 57 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry144

namespace Joint104.Literal.AngularCompletion.Entry144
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
end Joint104.Literal.AngularCompletion.Entry144
namespace Joint104.Literal.AngularCompletion.Entry144
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 16 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry144

namespace Joint104.Literal.AngularCompletion.Entry145
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[17]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[17]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry145
namespace Joint104.Literal.AngularCompletion.Entry145
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180N11D20B0.xs ++ BasisJ180N11D20B32.xs ++ BasisJ180N11D20B64.xs ++ BasisJ180N11D20B96.xs ++ BasisJ180N11D20B128.xs ++ BasisJ180N11D20B160.xs ++ BasisJ180N11D20B192.xs ++ BasisJ180N11D20B224.xs ++ BasisJ180N11D20B256.xs ++ BasisJ180N11D20B288.xs ++ BasisJ180N11D20B320.xs ++ BasisJ180N11D20B352.xs ++ BasisJ180N11D20B384.xs ++ BasisJ180N11D20B416.xs ++ BasisJ180N11D20B448.xs ++ BasisJ180N11D20B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180N11D20B0.proved BasisJ180N11D20B32.proved) BasisJ180N11D20B64.proved) BasisJ180N11D20B96.proved) BasisJ180N11D20B128.proved) BasisJ180N11D20B160.proved) BasisJ180N11D20B192.proved) BasisJ180N11D20B224.proved) BasisJ180N11D20B256.proved) BasisJ180N11D20B288.proved) BasisJ180N11D20B320.proved) BasisJ180N11D20B352.proved) BasisJ180N11D20B384.proved) BasisJ180N11D20B416.proved) BasisJ180N11D20B448.proved) BasisJ180N11D20B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry145

namespace Joint104.Literal.AngularCompletion.Entry145
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(3765644751789521, 2698463931410536)]
def process := scan 0 231 52 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 231 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 231 := both.1
theorem last : terminal angle 231 52 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry145

namespace Joint104.Literal.AngularCompletion.Entry145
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
end Joint104.Literal.AngularCompletion.Entry145
namespace Joint104.Literal.AngularCompletion.Entry145
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 17 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry145

namespace Joint104.Literal.AngularCompletion.Entry146
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[18]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[18]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry146
namespace Joint104.Literal.AngularCompletion.Entry146
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180P13D20B0.xs ++ BasisJ180P13D20B32.xs ++ BasisJ180P13D20B64.xs ++ BasisJ180P13D20B96.xs ++ BasisJ180P13D20B128.xs ++ BasisJ180P13D20B160.xs ++ BasisJ180P13D20B192.xs ++ BasisJ180P13D20B224.xs ++ BasisJ180P13D20B256.xs ++ BasisJ180P13D20B288.xs ++ BasisJ180P13D20B320.xs ++ BasisJ180P13D20B352.xs ++ BasisJ180P13D20B384.xs ++ BasisJ180P13D20B416.xs ++ BasisJ180P13D20B448.xs ++ BasisJ180P13D20B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180P13D20B0.proved BasisJ180P13D20B32.proved) BasisJ180P13D20B64.proved) BasisJ180P13D20B96.proved) BasisJ180P13D20B128.proved) BasisJ180P13D20B160.proved) BasisJ180P13D20B192.proved) BasisJ180P13D20B224.proved) BasisJ180P13D20B256.proved) BasisJ180P13D20B288.proved) BasisJ180P13D20B320.proved) BasisJ180P13D20B352.proved) BasisJ180P13D20B384.proved) BasisJ180P13D20B416.proved) BasisJ180P13D20B448.proved) BasisJ180P13D20B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry146

namespace Joint104.Literal.AngularCompletion.Entry146
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(3062590034629640, 471856764600552)]
def process := scan 0 231 52 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 231 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 231 := both.1
theorem last : terminal angle 231 52 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry146

namespace Joint104.Literal.AngularCompletion.Entry146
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
end Joint104.Literal.AngularCompletion.Entry146
namespace Joint104.Literal.AngularCompletion.Entry146
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 18 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry146

namespace Joint104.Literal.AngularCompletion.Entry147
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[19]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[19]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry147
namespace Joint104.Literal.AngularCompletion.Entry147
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180P9D1B0.xs ++ BasisJ180P9D1B32.xs ++ BasisJ180P9D1B64.xs ++ BasisJ180P9D1B96.xs ++ BasisJ180P9D1B128.xs ++ BasisJ180P9D1B160.xs ++ BasisJ180P9D1B192.xs ++ BasisJ180P9D1B224.xs ++ BasisJ180P9D1B256.xs ++ BasisJ180P9D1B288.xs ++ BasisJ180P9D1B320.xs ++ BasisJ180P9D1B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180P9D1B0.proved BasisJ180P9D1B32.proved) BasisJ180P9D1B64.proved) BasisJ180P9D1B96.proved) BasisJ180P9D1B128.proved) BasisJ180P9D1B160.proved) BasisJ180P9D1B192.proved) BasisJ180P9D1B224.proved) BasisJ180P9D1B256.proved) BasisJ180P9D1B288.proved) BasisJ180P9D1B320.proved) BasisJ180P9D1B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry147

namespace Joint104.Literal.AngularCompletion.Entry147
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(123857683407794561, 1232142903829942)]
def process := scan 0 225 57 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry147

namespace Joint104.Literal.AngularCompletion.Entry147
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
end Joint104.Literal.AngularCompletion.Entry147
namespace Joint104.Literal.AngularCompletion.Entry147
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 19 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry147

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run144 : Run Joint104.Angular.Entries01 Angular.bounds01 16 4 :=
  (chain (chain (one Entry144.correct) (one Entry145.correct)) (chain (one Entry146.correct) (one Entry147.correct)))
#print axioms run144
end Joint104.Literal.AngularCompletion
