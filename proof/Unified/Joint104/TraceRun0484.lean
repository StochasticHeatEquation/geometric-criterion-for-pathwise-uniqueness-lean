import Unified.Joint104.Knots280
import Unified.Joint104.Ranges03
import Unified.Joint104.ScanBasisJ280N19D20At0
import Unified.Joint104.ScanBasisJ280N19D20At1
import Unified.Joint104.ScanBasisJ280P0D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry484
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[100]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[100]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry484
namespace Joint104.Literal.AngularCompletion.Entry484
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280P0D1B0.xs ++ BasisJ280P0D1B32.xs ++ BasisJ280P0D1B64.xs ++ BasisJ280P0D1B96.xs ++ BasisJ280P0D1B128.xs ++ BasisJ280P0D1B160.xs ++ BasisJ280P0D1B192.xs ++ BasisJ280P0D1B224.xs ++ BasisJ280P0D1B256.xs ++ BasisJ280P0D1B288.xs ++ BasisJ280P0D1B320.xs ++ BasisJ280P0D1B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280P0D1B0.proved BasisJ280P0D1B32.proved) BasisJ280P0D1B64.proved) BasisJ280P0D1B96.proved) BasisJ280P0D1B128.proved) BasisJ280P0D1B160.proved) BasisJ280P0D1B192.proved) BasisJ280P0D1B224.proved) BasisJ280P0D1B256.proved) BasisJ280P0D1B288.proved) BasisJ280P0D1B320.proved) BasisJ280P0D1B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry484

namespace Joint104.Literal.AngularCompletion.Entry484
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(28823051902870189, 4700164991549930)]
def process := scan 0 227 55 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry484

namespace Joint104.Literal.AngularCompletion.Entry484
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
end Joint104.Literal.AngularCompletion.Entry484
namespace Joint104.Literal.AngularCompletion.Entry484
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 100 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry484

namespace Joint104.Literal.AngularCompletion.Entry485
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[101]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[101]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry485
namespace Joint104.Literal.AngularCompletion.Entry485
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280N19D20B0.xs ++ BasisJ280N19D20B32.xs ++ BasisJ280N19D20B64.xs ++ BasisJ280N19D20B96.xs ++ BasisJ280N19D20B128.xs ++ BasisJ280N19D20B160.xs ++ BasisJ280N19D20B192.xs ++ BasisJ280N19D20B224.xs ++ BasisJ280N19D20B256.xs ++ BasisJ280N19D20B288.xs ++ BasisJ280N19D20B320.xs ++ BasisJ280N19D20B352.xs ++ BasisJ280N19D20B384.xs ++ BasisJ280N19D20B416.xs ++ BasisJ280N19D20B448.xs ++ BasisJ280N19D20B480.xs ++ BasisJ280N19D20B512.xs ++ BasisJ280N19D20B544.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280N19D20B0.proved BasisJ280N19D20B32.proved) BasisJ280N19D20B64.proved) BasisJ280N19D20B96.proved) BasisJ280N19D20B128.proved) BasisJ280N19D20B160.proved) BasisJ280N19D20B192.proved) BasisJ280N19D20B224.proved) BasisJ280N19D20B256.proved) BasisJ280N19D20B288.proved) BasisJ280N19D20B320.proved) BasisJ280N19D20B352.proved) BasisJ280N19D20B384.proved) BasisJ280N19D20B416.proved) BasisJ280N19D20B448.proved) BasisJ280N19D20B480.proved) BasisJ280N19D20B512.proved) BasisJ280N19D20B544.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry485

namespace Joint104.Literal.AngularCompletion.Entry485
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(107797861016459433, 1601983799148722)]
def process := scan 0 228 57 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry485

namespace Joint104.Literal.AngularCompletion.Entry485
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
end Joint104.Literal.AngularCompletion.Entry485
namespace Joint104.Literal.AngularCompletion.Entry485
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 101 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry485

namespace Joint104.Literal.AngularCompletion.Entry486
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[102]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[102]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry486
namespace Joint104.Literal.AngularCompletion.Entry486
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280N19D20B0.xs ++ BasisJ280N19D20B32.xs ++ BasisJ280N19D20B64.xs ++ BasisJ280N19D20B96.xs ++ BasisJ280N19D20B128.xs ++ BasisJ280N19D20B160.xs ++ BasisJ280N19D20B192.xs ++ BasisJ280N19D20B224.xs ++ BasisJ280N19D20B256.xs ++ BasisJ280N19D20B288.xs ++ BasisJ280N19D20B320.xs ++ BasisJ280N19D20B352.xs ++ BasisJ280N19D20B384.xs ++ BasisJ280N19D20B416.xs ++ BasisJ280N19D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280N19D20B0.proved BasisJ280N19D20B32.proved) BasisJ280N19D20B64.proved) BasisJ280N19D20B96.proved) BasisJ280N19D20B128.proved) BasisJ280N19D20B160.proved) BasisJ280N19D20B192.proved) BasisJ280N19D20B224.proved) BasisJ280N19D20B256.proved) BasisJ280N19D20B288.proved) BasisJ280N19D20B320.proved) BasisJ280N19D20B352.proved) BasisJ280N19D20B384.proved) BasisJ280N19D20B416.proved) BasisJ280N19D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry486

namespace Joint104.Literal.AngularCompletion.Entry486
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(93555096832357227, 229756988245108)]
def process := scan 0 228 57 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry486

namespace Joint104.Literal.AngularCompletion.Entry486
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
end Joint104.Literal.AngularCompletion.Entry486
namespace Joint104.Literal.AngularCompletion.Entry486
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 102 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry486

namespace Joint104.Literal.AngularCompletion.Entry487
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[103]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[103]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry487
namespace Joint104.Literal.AngularCompletion.Entry487
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280N19D20B0.xs ++ BasisJ280N19D20B32.xs ++ BasisJ280N19D20B64.xs ++ BasisJ280N19D20B96.xs ++ BasisJ280N19D20B128.xs ++ BasisJ280N19D20B160.xs ++ BasisJ280N19D20B192.xs ++ BasisJ280N19D20B224.xs ++ BasisJ280N19D20B256.xs ++ BasisJ280N19D20B288.xs ++ BasisJ280N19D20B320.xs ++ BasisJ280N19D20B352.xs ++ BasisJ280N19D20B384.xs ++ BasisJ280N19D20B416.xs ++ BasisJ280N19D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280N19D20B0.proved BasisJ280N19D20B32.proved) BasisJ280N19D20B64.proved) BasisJ280N19D20B96.proved) BasisJ280N19D20B128.proved) BasisJ280N19D20B160.proved) BasisJ280N19D20B192.proved) BasisJ280N19D20B224.proved) BasisJ280N19D20B256.proved) BasisJ280N19D20B288.proved) BasisJ280N19D20B320.proved) BasisJ280N19D20B352.proved) BasisJ280N19D20B384.proved) BasisJ280N19D20B416.proved) BasisJ280N19D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry487

namespace Joint104.Literal.AngularCompletion.Entry487
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(74843439209196860, 248995827431970)]
def process := scan 0 227 57 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry487

namespace Joint104.Literal.AngularCompletion.Entry487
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
end Joint104.Literal.AngularCompletion.Entry487
namespace Joint104.Literal.AngularCompletion.Entry487
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 103 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry487

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run484 : Run Joint104.Angular.Entries03 Angular.bounds03 100 4 :=
  (chain (chain (one Entry484.correct) (one Entry485.correct)) (chain (one Entry486.correct) (one Entry487.correct)))
#print axioms run484
end Joint104.Literal.AngularCompletion
