import Unified.Joint104.Knots340
import Unified.Joint104.Ranges10
import Unified.Joint104.ScanBasisJ340N19D20At0
import Unified.Joint104.ScanBasisJ340N19D20At1
import Unified.Joint104.ScanBasisJ340P0D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1368
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[88]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[88]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1368
namespace Joint104.Literal.AngularCompletion.Entry1368
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340P0D1B0.xs ++ BasisJ340P0D1B32.xs ++ BasisJ340P0D1B64.xs ++ BasisJ340P0D1B96.xs ++ BasisJ340P0D1B128.xs ++ BasisJ340P0D1B160.xs ++ BasisJ340P0D1B192.xs ++ BasisJ340P0D1B224.xs ++ BasisJ340P0D1B256.xs ++ BasisJ340P0D1B288.xs ++ BasisJ340P0D1B320.xs ++ BasisJ340P0D1B352.xs ++ BasisJ340P0D1B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340P0D1B0.proved BasisJ340P0D1B32.proved) BasisJ340P0D1B64.proved) BasisJ340P0D1B96.proved) BasisJ340P0D1B128.proved) BasisJ340P0D1B160.proved) BasisJ340P0D1B192.proved) BasisJ340P0D1B224.proved) BasisJ340P0D1B256.proved) BasisJ340P0D1B288.proved) BasisJ340P0D1B320.proved) BasisJ340P0D1B352.proved) BasisJ340P0D1B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1368

namespace Joint104.Literal.AngularCompletion.Entry1368
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(28823054158095721, 6427634243346690)]
def process := scan 0 227 55 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1368

namespace Joint104.Literal.AngularCompletion.Entry1368
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid340.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots340,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid340.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1368
namespace Joint104.Literal.AngularCompletion.Entry1368
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 88 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1368

namespace Joint104.Literal.AngularCompletion.Entry1369
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[89]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[89]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1369
namespace Joint104.Literal.AngularCompletion.Entry1369
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340P0D1B0.xs ++ BasisJ340P0D1B32.xs ++ BasisJ340P0D1B64.xs ++ BasisJ340P0D1B96.xs ++ BasisJ340P0D1B128.xs ++ BasisJ340P0D1B160.xs ++ BasisJ340P0D1B192.xs ++ BasisJ340P0D1B224.xs ++ BasisJ340P0D1B256.xs ++ BasisJ340P0D1B288.xs ++ BasisJ340P0D1B320.xs ++ BasisJ340P0D1B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340P0D1B0.proved BasisJ340P0D1B32.proved) BasisJ340P0D1B64.proved) BasisJ340P0D1B96.proved) BasisJ340P0D1B128.proved) BasisJ340P0D1B160.proved) BasisJ340P0D1B192.proved) BasisJ340P0D1B224.proved) BasisJ340P0D1B256.proved) BasisJ340P0D1B288.proved) BasisJ340P0D1B320.proved) BasisJ340P0D1B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1369

namespace Joint104.Literal.AngularCompletion.Entry1369
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(28823067286706322, 4970989947397610)]
def process := scan 0 227 55 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1369

namespace Joint104.Literal.AngularCompletion.Entry1369
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid340.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots340,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid340.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1369
namespace Joint104.Literal.AngularCompletion.Entry1369
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 89 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1369

namespace Joint104.Literal.AngularCompletion.Entry1370
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[90]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[90]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1370
namespace Joint104.Literal.AngularCompletion.Entry1370
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340P0D1B0.xs ++ BasisJ340P0D1B32.xs ++ BasisJ340P0D1B64.xs ++ BasisJ340P0D1B96.xs ++ BasisJ340P0D1B128.xs ++ BasisJ340P0D1B160.xs ++ BasisJ340P0D1B192.xs ++ BasisJ340P0D1B224.xs ++ BasisJ340P0D1B256.xs ++ BasisJ340P0D1B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340P0D1B0.proved BasisJ340P0D1B32.proved) BasisJ340P0D1B64.proved) BasisJ340P0D1B96.proved) BasisJ340P0D1B128.proved) BasisJ340P0D1B160.proved) BasisJ340P0D1B192.proved) BasisJ340P0D1B224.proved) BasisJ340P0D1B256.proved) BasisJ340P0D1B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1370

namespace Joint104.Literal.AngularCompletion.Entry1370
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(57646168964069999, 4074480402183612)]
def process := scan 0 226 56 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 56 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1370

namespace Joint104.Literal.AngularCompletion.Entry1370
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid340.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots340,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid340.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1370
namespace Joint104.Literal.AngularCompletion.Entry1370
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 90 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1370

namespace Joint104.Literal.AngularCompletion.Entry1371
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[91]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[91]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1371
namespace Joint104.Literal.AngularCompletion.Entry1371
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340N19D20B0.xs ++ BasisJ340N19D20B32.xs ++ BasisJ340N19D20B64.xs ++ BasisJ340N19D20B96.xs ++ BasisJ340N19D20B128.xs ++ BasisJ340N19D20B160.xs ++ BasisJ340N19D20B192.xs ++ BasisJ340N19D20B224.xs ++ BasisJ340N19D20B256.xs ++ BasisJ340N19D20B288.xs ++ BasisJ340N19D20B320.xs ++ BasisJ340N19D20B352.xs ++ BasisJ340N19D20B384.xs ++ BasisJ340N19D20B416.xs ++ BasisJ340N19D20B448.xs ++ BasisJ340N19D20B480.xs ++ BasisJ340N19D20B512.xs ++ BasisJ340N19D20B544.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340N19D20B0.proved BasisJ340N19D20B32.proved) BasisJ340N19D20B64.proved) BasisJ340N19D20B96.proved) BasisJ340N19D20B128.proved) BasisJ340N19D20B160.proved) BasisJ340N19D20B192.proved) BasisJ340N19D20B224.proved) BasisJ340N19D20B256.proved) BasisJ340N19D20B288.proved) BasisJ340N19D20B320.proved) BasisJ340N19D20B352.proved) BasisJ340N19D20B384.proved) BasisJ340N19D20B416.proved) BasisJ340N19D20B448.proved) BasisJ340N19D20B480.proved) BasisJ340N19D20B512.proved) BasisJ340N19D20B544.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1371

namespace Joint104.Literal.AngularCompletion.Entry1371
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(84246823306887118, 513709326600186)]
def process := scan 0 228 57 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1371

namespace Joint104.Literal.AngularCompletion.Entry1371
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid340.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots340,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid340.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1371
namespace Joint104.Literal.AngularCompletion.Entry1371
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 91 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1371

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1368 : Run Joint104.Angular.Entries10 Angular.bounds10 88 4 :=
  (chain (chain (one Entry1368.correct) (one Entry1369.correct)) (chain (one Entry1370.correct) (one Entry1371.correct)))
#print axioms run1368
end Joint104.Literal.AngularCompletion
