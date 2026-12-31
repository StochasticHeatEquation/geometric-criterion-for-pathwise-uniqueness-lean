import Unified.Joint104.Knots280
import Unified.Joint104.Ranges03
import Unified.Joint104.ScanBasisJ280N11D20At0
import Unified.Joint104.ScanBasisJ280N19D20At0
import Unified.Joint104.ScanBasisJ280P13D20At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry504
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[120]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[120]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry504
namespace Joint104.Literal.AngularCompletion.Entry504
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280N11D20B0.xs ++ BasisJ280N11D20B32.xs ++ BasisJ280N11D20B64.xs ++ BasisJ280N11D20B96.xs ++ BasisJ280N11D20B128.xs ++ BasisJ280N11D20B160.xs ++ BasisJ280N11D20B192.xs ++ BasisJ280N11D20B224.xs ++ BasisJ280N11D20B256.xs ++ BasisJ280N11D20B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280N11D20B0.proved BasisJ280N11D20B32.proved) BasisJ280N11D20B64.proved) BasisJ280N11D20B96.proved) BasisJ280N11D20B128.proved) BasisJ280N11D20B160.proved) BasisJ280N11D20B192.proved) BasisJ280N11D20B224.proved) BasisJ280N11D20B256.proved) BasisJ280N11D20B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry504

namespace Joint104.Literal.AngularCompletion.Entry504
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(134465192763663720, 6332229204082798)]
def process := scan 0 225 57 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry504

namespace Joint104.Literal.AngularCompletion.Entry504
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid280.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots280,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid280.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry504
namespace Joint104.Literal.AngularCompletion.Entry504
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 120 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry504

namespace Joint104.Literal.AngularCompletion.Entry505
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[121]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[121]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry505
namespace Joint104.Literal.AngularCompletion.Entry505
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280N11D20B0.xs ++ BasisJ280N11D20B32.xs ++ BasisJ280N11D20B64.xs ++ BasisJ280N11D20B96.xs ++ BasisJ280N11D20B128.xs ++ BasisJ280N11D20B160.xs ++ BasisJ280N11D20B192.xs ++ BasisJ280N11D20B224.xs ++ BasisJ280N11D20B256.xs ++ BasisJ280N11D20B288.xs ++ BasisJ280N11D20B320.xs ++ BasisJ280N11D20B352.xs ++ BasisJ280N11D20B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280N11D20B0.proved BasisJ280N11D20B32.proved) BasisJ280N11D20B64.proved) BasisJ280N11D20B96.proved) BasisJ280N11D20B128.proved) BasisJ280N11D20B160.proved) BasisJ280N11D20B192.proved) BasisJ280N11D20B224.proved) BasisJ280N11D20B256.proved) BasisJ280N11D20B288.proved) BasisJ280N11D20B320.proved) BasisJ280N11D20B352.proved) BasisJ280N11D20B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry505

namespace Joint104.Literal.AngularCompletion.Entry505
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(28573913519820579, 2255000995439549)]
def process := scan 0 228 55 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry505

namespace Joint104.Literal.AngularCompletion.Entry505
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid280.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots280,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid280.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry505
namespace Joint104.Literal.AngularCompletion.Entry505
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 121 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry505

namespace Joint104.Literal.AngularCompletion.Entry506
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[122]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[122]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry506
namespace Joint104.Literal.AngularCompletion.Entry506
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280P13D20B0.xs ++ BasisJ280P13D20B32.xs ++ BasisJ280P13D20B64.xs ++ BasisJ280P13D20B96.xs ++ BasisJ280P13D20B128.xs ++ BasisJ280P13D20B160.xs ++ BasisJ280P13D20B192.xs ++ BasisJ280P13D20B224.xs ++ BasisJ280P13D20B256.xs ++ BasisJ280P13D20B288.xs ++ BasisJ280P13D20B320.xs ++ BasisJ280P13D20B352.xs ++ BasisJ280P13D20B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280P13D20B0.proved BasisJ280P13D20B32.proved) BasisJ280P13D20B64.proved) BasisJ280P13D20B96.proved) BasisJ280P13D20B128.proved) BasisJ280P13D20B160.proved) BasisJ280P13D20B192.proved) BasisJ280P13D20B224.proved) BasisJ280P13D20B256.proved) BasisJ280P13D20B288.proved) BasisJ280P13D20B320.proved) BasisJ280P13D20B352.proved) BasisJ280P13D20B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry506

namespace Joint104.Literal.AngularCompletion.Entry506
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(12527517589038074, 2531095190681030)]
def process := scan 0 228 54 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry506

namespace Joint104.Literal.AngularCompletion.Entry506
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid280.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots280,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid280.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry506
namespace Joint104.Literal.AngularCompletion.Entry506
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 122 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry506

namespace Joint104.Literal.AngularCompletion.Entry507
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[123]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[123]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry507
namespace Joint104.Literal.AngularCompletion.Entry507
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280N19D20B0.xs ++ BasisJ280N19D20B32.xs ++ BasisJ280N19D20B64.xs ++ BasisJ280N19D20B96.xs ++ BasisJ280N19D20B128.xs ++ BasisJ280N19D20B160.xs ++ BasisJ280N19D20B192.xs ++ BasisJ280N19D20B224.xs ++ BasisJ280N19D20B256.xs ++ BasisJ280N19D20B288.xs ++ BasisJ280N19D20B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280N19D20B0.proved BasisJ280N19D20B32.proved) BasisJ280N19D20B64.proved) BasisJ280N19D20B96.proved) BasisJ280N19D20B128.proved) BasisJ280N19D20B160.proved) BasisJ280N19D20B192.proved) BasisJ280N19D20B224.proved) BasisJ280N19D20B256.proved) BasisJ280N19D20B288.proved) BasisJ280N19D20B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry507

namespace Joint104.Literal.AngularCompletion.Entry507
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(79522157230522429, 101724985294912)]
def process := scan 0 229 57 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry507

namespace Joint104.Literal.AngularCompletion.Entry507
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid280.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots280,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid280.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry507
namespace Joint104.Literal.AngularCompletion.Entry507
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 123 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry507

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run504 : Run Joint104.Angular.Entries03 Angular.bounds03 120 4 :=
  (chain (chain (one Entry504.correct) (one Entry505.correct)) (chain (one Entry506.correct) (one Entry507.correct)))
#print axioms run504
end Joint104.Literal.AngularCompletion
