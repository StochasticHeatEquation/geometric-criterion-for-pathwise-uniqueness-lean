import Unified.Joint104.Knots280
import Unified.Joint104.Ranges03
import Unified.Joint104.ScanBasisJ280P0D1At0
import Unified.Joint104.ScanBasisJ280P0D1At1
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry480
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[96]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[96]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry480
namespace Joint104.Literal.AngularCompletion.Entry480
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280P0D1B0.xs ++ BasisJ280P0D1B32.xs ++ BasisJ280P0D1B64.xs ++ BasisJ280P0D1B96.xs ++ BasisJ280P0D1B128.xs ++ BasisJ280P0D1B160.xs ++ BasisJ280P0D1B192.xs ++ BasisJ280P0D1B224.xs ++ BasisJ280P0D1B256.xs ++ BasisJ280P0D1B288.xs ++ BasisJ280P0D1B320.xs ++ BasisJ280P0D1B352.xs ++ BasisJ280P0D1B384.xs ++ BasisJ280P0D1B416.xs ++ BasisJ280P0D1B448.xs ++ BasisJ280P0D1B480.xs ++ BasisJ280P0D1B512.xs ++ BasisJ280P0D1B544.xs ++ BasisJ280P0D1B576.xs ++ BasisJ280P0D1B608.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280P0D1B0.proved BasisJ280P0D1B32.proved) BasisJ280P0D1B64.proved) BasisJ280P0D1B96.proved) BasisJ280P0D1B128.proved) BasisJ280P0D1B160.proved) BasisJ280P0D1B192.proved) BasisJ280P0D1B224.proved) BasisJ280P0D1B256.proved) BasisJ280P0D1B288.proved) BasisJ280P0D1B320.proved) BasisJ280P0D1B352.proved) BasisJ280P0D1B384.proved) BasisJ280P0D1B416.proved) BasisJ280P0D1B448.proved) BasisJ280P0D1B480.proved) BasisJ280P0D1B512.proved) BasisJ280P0D1B544.proved) BasisJ280P0D1B576.proved) BasisJ280P0D1B608.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry480

namespace Joint104.Literal.AngularCompletion.Entry480
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(1537731801293517, 1107551276718894)]
def process := scan 0 233 51 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 233 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 233 := both.1
theorem last : terminal angle 233 51 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry480

namespace Joint104.Literal.AngularCompletion.Entry480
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
end Joint104.Literal.AngularCompletion.Entry480
namespace Joint104.Literal.AngularCompletion.Entry480
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 96 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry480

namespace Joint104.Literal.AngularCompletion.Entry481
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[97]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[97]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry481
namespace Joint104.Literal.AngularCompletion.Entry481
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280P0D1B0.xs ++ BasisJ280P0D1B32.xs ++ BasisJ280P0D1B64.xs ++ BasisJ280P0D1B96.xs ++ BasisJ280P0D1B128.xs ++ BasisJ280P0D1B160.xs ++ BasisJ280P0D1B192.xs ++ BasisJ280P0D1B224.xs ++ BasisJ280P0D1B256.xs ++ BasisJ280P0D1B288.xs ++ BasisJ280P0D1B320.xs ++ BasisJ280P0D1B352.xs ++ BasisJ280P0D1B384.xs ++ BasisJ280P0D1B416.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280P0D1B0.proved BasisJ280P0D1B32.proved) BasisJ280P0D1B64.proved) BasisJ280P0D1B96.proved) BasisJ280P0D1B128.proved) BasisJ280P0D1B160.proved) BasisJ280P0D1B192.proved) BasisJ280P0D1B224.proved) BasisJ280P0D1B256.proved) BasisJ280P0D1B288.proved) BasisJ280P0D1B320.proved) BasisJ280P0D1B352.proved) BasisJ280P0D1B384.proved) BasisJ280P0D1B416.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry481

namespace Joint104.Literal.AngularCompletion.Entry481
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(92747762883107546, 889653601812862)]
def process := scan 0 226 57 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry481

namespace Joint104.Literal.AngularCompletion.Entry481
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
end Joint104.Literal.AngularCompletion.Entry481
namespace Joint104.Literal.AngularCompletion.Entry481
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 97 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry481

namespace Joint104.Literal.AngularCompletion.Entry482
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[98]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[98]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry482
namespace Joint104.Literal.AngularCompletion.Entry482
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280P0D1B0.xs ++ BasisJ280P0D1B32.xs ++ BasisJ280P0D1B64.xs ++ BasisJ280P0D1B96.xs ++ BasisJ280P0D1B128.xs ++ BasisJ280P0D1B160.xs ++ BasisJ280P0D1B192.xs ++ BasisJ280P0D1B224.xs ++ BasisJ280P0D1B256.xs ++ BasisJ280P0D1B288.xs ++ BasisJ280P0D1B320.xs ++ BasisJ280P0D1B352.xs ++ BasisJ280P0D1B384.xs ++ BasisJ280P0D1B416.xs ++ BasisJ280P0D1B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280P0D1B0.proved BasisJ280P0D1B32.proved) BasisJ280P0D1B64.proved) BasisJ280P0D1B96.proved) BasisJ280P0D1B128.proved) BasisJ280P0D1B160.proved) BasisJ280P0D1B192.proved) BasisJ280P0D1B224.proved) BasisJ280P0D1B256.proved) BasisJ280P0D1B288.proved) BasisJ280P0D1B320.proved) BasisJ280P0D1B352.proved) BasisJ280P0D1B384.proved) BasisJ280P0D1B416.proved) BasisJ280P0D1B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry482

namespace Joint104.Literal.AngularCompletion.Entry482
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(8518883798387335, 12131408591624352)]
def process := scan 0 229 53 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 53 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry482

namespace Joint104.Literal.AngularCompletion.Entry482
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
end Joint104.Literal.AngularCompletion.Entry482
namespace Joint104.Literal.AngularCompletion.Entry482
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 98 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry482

namespace Joint104.Literal.AngularCompletion.Entry483
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[99]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[99]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry483
namespace Joint104.Literal.AngularCompletion.Entry483
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280P0D1B0.xs ++ BasisJ280P0D1B32.xs ++ BasisJ280P0D1B64.xs ++ BasisJ280P0D1B96.xs ++ BasisJ280P0D1B128.xs ++ BasisJ280P0D1B160.xs ++ BasisJ280P0D1B192.xs ++ BasisJ280P0D1B224.xs ++ BasisJ280P0D1B256.xs ++ BasisJ280P0D1B288.xs ++ BasisJ280P0D1B320.xs ++ BasisJ280P0D1B352.xs ++ BasisJ280P0D1B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280P0D1B0.proved BasisJ280P0D1B32.proved) BasisJ280P0D1B64.proved) BasisJ280P0D1B96.proved) BasisJ280P0D1B128.proved) BasisJ280P0D1B160.proved) BasisJ280P0D1B192.proved) BasisJ280P0D1B224.proved) BasisJ280P0D1B256.proved) BasisJ280P0D1B288.proved) BasisJ280P0D1B320.proved) BasisJ280P0D1B352.proved) BasisJ280P0D1B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry483

namespace Joint104.Literal.AngularCompletion.Entry483
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(14450677341918086, 6639514214885686)]
def process := scan 0 228 54 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry483

namespace Joint104.Literal.AngularCompletion.Entry483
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
end Joint104.Literal.AngularCompletion.Entry483
namespace Joint104.Literal.AngularCompletion.Entry483
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 99 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry483

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run480 : Run Joint104.Angular.Entries03 Angular.bounds03 96 4 :=
  (chain (chain (one Entry480.correct) (one Entry481.correct)) (chain (one Entry482.correct) (one Entry483.correct)))
#print axioms run480
end Joint104.Literal.AngularCompletion
