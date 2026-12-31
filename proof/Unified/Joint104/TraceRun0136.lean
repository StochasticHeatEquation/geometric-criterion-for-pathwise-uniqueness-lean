import Unified.Joint104.Knots180
import Unified.Joint104.Ranges01
import Unified.Joint104.ScanBasisJ180N19D20At0
import Unified.Joint104.ScanBasisJ180N19D20At1
import Unified.Joint104.ScanBasisJ180P0D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry136
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[8]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[8]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry136
namespace Joint104.Literal.AngularCompletion.Entry136
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180P0D1B0.xs ++ BasisJ180P0D1B32.xs ++ BasisJ180P0D1B64.xs ++ BasisJ180P0D1B96.xs ++ BasisJ180P0D1B128.xs ++ BasisJ180P0D1B160.xs ++ BasisJ180P0D1B192.xs ++ BasisJ180P0D1B224.xs ++ BasisJ180P0D1B256.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180P0D1B0.proved BasisJ180P0D1B32.proved) BasisJ180P0D1B64.proved) BasisJ180P0D1B96.proved) BasisJ180P0D1B128.proved) BasisJ180P0D1B160.proved) BasisJ180P0D1B192.proved) BasisJ180P0D1B224.proved) BasisJ180P0D1B256.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry136

namespace Joint104.Literal.AngularCompletion.Entry136
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(57646125011072116, 2010742853493297)]
def process := scan 0 226 56 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 56 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry136

namespace Joint104.Literal.AngularCompletion.Entry136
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
end Joint104.Literal.AngularCompletion.Entry136
namespace Joint104.Literal.AngularCompletion.Entry136
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 8 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry136

namespace Joint104.Literal.AngularCompletion.Entry137
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[9]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[9]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry137
namespace Joint104.Literal.AngularCompletion.Entry137
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180N19D20B0.xs ++ BasisJ180N19D20B32.xs ++ BasisJ180N19D20B64.xs ++ BasisJ180N19D20B96.xs ++ BasisJ180N19D20B128.xs ++ BasisJ180N19D20B160.xs ++ BasisJ180N19D20B192.xs ++ BasisJ180N19D20B224.xs ++ BasisJ180N19D20B256.xs ++ BasisJ180N19D20B288.xs ++ BasisJ180N19D20B320.xs ++ BasisJ180N19D20B352.xs ++ BasisJ180N19D20B384.xs ++ BasisJ180N19D20B416.xs ++ BasisJ180N19D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180N19D20B0.proved BasisJ180N19D20B32.proved) BasisJ180N19D20B64.proved) BasisJ180N19D20B96.proved) BasisJ180N19D20B128.proved) BasisJ180N19D20B160.proved) BasisJ180N19D20B192.proved) BasisJ180N19D20B224.proved) BasisJ180N19D20B256.proved) BasisJ180N19D20B288.proved) BasisJ180N19D20B320.proved) BasisJ180N19D20B352.proved) BasisJ180N19D20B384.proved) BasisJ180N19D20B416.proved) BasisJ180N19D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry137

namespace Joint104.Literal.AngularCompletion.Entry137
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(114079946489258145, 277565438903146)]
def process := scan 0 228 57 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry137

namespace Joint104.Literal.AngularCompletion.Entry137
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
end Joint104.Literal.AngularCompletion.Entry137
namespace Joint104.Literal.AngularCompletion.Entry137
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 9 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry137

namespace Joint104.Literal.AngularCompletion.Entry138
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[10]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[10]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry138
namespace Joint104.Literal.AngularCompletion.Entry138
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180N19D20B0.xs ++ BasisJ180N19D20B32.xs ++ BasisJ180N19D20B64.xs ++ BasisJ180N19D20B96.xs ++ BasisJ180N19D20B128.xs ++ BasisJ180N19D20B160.xs ++ BasisJ180N19D20B192.xs ++ BasisJ180N19D20B224.xs ++ BasisJ180N19D20B256.xs ++ BasisJ180N19D20B288.xs ++ BasisJ180N19D20B320.xs ++ BasisJ180N19D20B352.xs ++ BasisJ180N19D20B384.xs ++ BasisJ180N19D20B416.xs ++ BasisJ180N19D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180N19D20B0.proved BasisJ180N19D20B32.proved) BasisJ180N19D20B64.proved) BasisJ180N19D20B96.proved) BasisJ180N19D20B128.proved) BasisJ180N19D20B160.proved) BasisJ180N19D20B192.proved) BasisJ180N19D20B224.proved) BasisJ180N19D20B256.proved) BasisJ180N19D20B288.proved) BasisJ180N19D20B320.proved) BasisJ180N19D20B352.proved) BasisJ180N19D20B384.proved) BasisJ180N19D20B416.proved) BasisJ180N19D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry138

namespace Joint104.Literal.AngularCompletion.Entry138
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(118658801967655188, 1247206493795475)]
def process := scan 0 227 57 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry138

namespace Joint104.Literal.AngularCompletion.Entry138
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
end Joint104.Literal.AngularCompletion.Entry138
namespace Joint104.Literal.AngularCompletion.Entry138
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 10 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry138

namespace Joint104.Literal.AngularCompletion.Entry139
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[11]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[11]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry139
namespace Joint104.Literal.AngularCompletion.Entry139
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180N19D20B0.xs ++ BasisJ180N19D20B32.xs ++ BasisJ180N19D20B64.xs ++ BasisJ180N19D20B96.xs ++ BasisJ180N19D20B128.xs ++ BasisJ180N19D20B160.xs ++ BasisJ180N19D20B192.xs ++ BasisJ180N19D20B224.xs ++ BasisJ180N19D20B256.xs ++ BasisJ180N19D20B288.xs ++ BasisJ180N19D20B320.xs ++ BasisJ180N19D20B352.xs ++ BasisJ180N19D20B384.xs ++ BasisJ180N19D20B416.xs ++ BasisJ180N19D20B448.xs ++ BasisJ180N19D20B480.xs ++ BasisJ180N19D20B512.xs ++ BasisJ180N19D20B544.xs ++ BasisJ180N19D20B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180N19D20B0.proved BasisJ180N19D20B32.proved) BasisJ180N19D20B64.proved) BasisJ180N19D20B96.proved) BasisJ180N19D20B128.proved) BasisJ180N19D20B160.proved) BasisJ180N19D20B192.proved) BasisJ180N19D20B224.proved) BasisJ180N19D20B256.proved) BasisJ180N19D20B288.proved) BasisJ180N19D20B320.proved) BasisJ180N19D20B352.proved) BasisJ180N19D20B384.proved) BasisJ180N19D20B416.proved) BasisJ180N19D20B448.proved) BasisJ180N19D20B480.proved) BasisJ180N19D20B512.proved) BasisJ180N19D20B544.proved) BasisJ180N19D20B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry139

namespace Joint104.Literal.AngularCompletion.Entry139
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(1515128304563495, 89275721932604)]
def process := scan 0 235 51 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 235 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 235 := both.1
theorem last : terminal angle 235 51 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry139

namespace Joint104.Literal.AngularCompletion.Entry139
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
end Joint104.Literal.AngularCompletion.Entry139
namespace Joint104.Literal.AngularCompletion.Entry139
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 11 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry139

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run136 : Run Joint104.Angular.Entries01 Angular.bounds01 8 4 :=
  (chain (chain (one Entry136.correct) (one Entry137.correct)) (chain (one Entry138.correct) (one Entry139.correct)))
#print axioms run136
end Joint104.Literal.AngularCompletion
