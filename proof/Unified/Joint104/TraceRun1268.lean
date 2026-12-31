import Unified.Joint104.Knots334
import Unified.Joint104.Ranges09
import Unified.Joint104.ScanBasisJ334N11D20At0
import Unified.Joint104.ScanBasisJ334P13D20At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1268
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries09[116]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds09[116]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1268
namespace Joint104.Literal.AngularCompletion.Entry1268
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ334P13D20B0.xs ++ BasisJ334P13D20B32.xs ++ BasisJ334P13D20B64.xs ++ BasisJ334P13D20B96.xs ++ BasisJ334P13D20B128.xs ++ BasisJ334P13D20B160.xs ++ BasisJ334P13D20B192.xs ++ BasisJ334P13D20B224.xs ++ BasisJ334P13D20B256.xs ++ BasisJ334P13D20B288.xs ++ BasisJ334P13D20B320.xs ++ BasisJ334P13D20B352.xs ++ BasisJ334P13D20B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ334P13D20B0.proved BasisJ334P13D20B32.proved) BasisJ334P13D20B64.proved) BasisJ334P13D20B96.proved) BasisJ334P13D20B128.proved) BasisJ334P13D20B160.proved) BasisJ334P13D20B192.proved) BasisJ334P13D20B224.proved) BasisJ334P13D20B256.proved) BasisJ334P13D20B288.proved) BasisJ334P13D20B320.proved) BasisJ334P13D20B352.proved) BasisJ334P13D20B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1268

namespace Joint104.Literal.AngularCompletion.Entry1268
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(11707917619401801, 2751815882240807)]
def process := scan 0 228 54 points grid334.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1268

namespace Joint104.Literal.AngularCompletion.Entry1268
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid334.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots334,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid334.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1268
namespace Joint104.Literal.AngularCompletion.Entry1268
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries09 bounds09 116 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1268

namespace Joint104.Literal.AngularCompletion.Entry1269
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries09[117]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds09[117]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1269
namespace Joint104.Literal.AngularCompletion.Entry1269
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ334N11D20B0.xs ++ BasisJ334N11D20B32.xs ++ BasisJ334N11D20B64.xs ++ BasisJ334N11D20B96.xs ++ BasisJ334N11D20B128.xs ++ BasisJ334N11D20B160.xs ++ BasisJ334N11D20B192.xs ++ BasisJ334N11D20B224.xs ++ BasisJ334N11D20B256.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ334N11D20B0.proved BasisJ334N11D20B32.proved) BasisJ334N11D20B64.proved) BasisJ334N11D20B96.proved) BasisJ334N11D20B128.proved) BasisJ334N11D20B160.proved) BasisJ334N11D20B192.proved) BasisJ334N11D20B224.proved) BasisJ334N11D20B256.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1269

namespace Joint104.Literal.AngularCompletion.Entry1269
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(131112276470983755, 4699284164513986)]
def process := scan 0 225 57 points grid334.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1269

namespace Joint104.Literal.AngularCompletion.Entry1269
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid334.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots334,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid334.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1269
namespace Joint104.Literal.AngularCompletion.Entry1269
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries09 bounds09 117 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1269

namespace Joint104.Literal.AngularCompletion.Entry1270
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries09[118]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds09[118]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1270
namespace Joint104.Literal.AngularCompletion.Entry1270
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ334N11D20B0.xs ++ BasisJ334N11D20B32.xs ++ BasisJ334N11D20B64.xs ++ BasisJ334N11D20B96.xs ++ BasisJ334N11D20B128.xs ++ BasisJ334N11D20B160.xs ++ BasisJ334N11D20B192.xs ++ BasisJ334N11D20B224.xs ++ BasisJ334N11D20B256.xs ++ BasisJ334N11D20B288.xs ++ BasisJ334N11D20B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ334N11D20B0.proved BasisJ334N11D20B32.proved) BasisJ334N11D20B64.proved) BasisJ334N11D20B96.proved) BasisJ334N11D20B128.proved) BasisJ334N11D20B160.proved) BasisJ334N11D20B192.proved) BasisJ334N11D20B224.proved) BasisJ334N11D20B256.proved) BasisJ334N11D20B288.proved) BasisJ334N11D20B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1270

namespace Joint104.Literal.AngularCompletion.Entry1270
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(55722808890624700, 2172044970481466)]
def process := scan 0 227 56 points grid334.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 56 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1270

namespace Joint104.Literal.AngularCompletion.Entry1270
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid334.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots334,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid334.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1270
namespace Joint104.Literal.AngularCompletion.Entry1270
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries09 bounds09 118 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1270

namespace Joint104.Literal.AngularCompletion.Entry1271
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries09[119]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds09[119]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1271
namespace Joint104.Literal.AngularCompletion.Entry1271
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ334N11D20B0.xs ++ BasisJ334N11D20B32.xs ++ BasisJ334N11D20B64.xs ++ BasisJ334N11D20B96.xs ++ BasisJ334N11D20B128.xs ++ BasisJ334N11D20B160.xs ++ BasisJ334N11D20B192.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ334N11D20B0.proved BasisJ334N11D20B32.proved) BasisJ334N11D20B64.proved) BasisJ334N11D20B96.proved) BasisJ334N11D20B128.proved) BasisJ334N11D20B160.proved) BasisJ334N11D20B192.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1271

namespace Joint104.Literal.AngularCompletion.Entry1271
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(104889620060744857, 1850215681431413)]
def process := scan 0 224 57 points grid334.pick
def shifts := List.range 1
theorem both : degree 0 points = 224 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 224 := both.1
theorem last : terminal angle 224 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1271

namespace Joint104.Literal.AngularCompletion.Entry1271
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid334.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots334,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid334.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1271
namespace Joint104.Literal.AngularCompletion.Entry1271
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries09 bounds09 119 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1271

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1268 : Run Joint104.Angular.Entries09 Angular.bounds09 116 4 :=
  (chain (chain (one Entry1268.correct) (one Entry1269.correct)) (chain (one Entry1270.correct) (one Entry1271.correct)))
#print axioms run1268
end Joint104.Literal.AngularCompletion
