import Unified.Joint104.Knots280
import Unified.Joint104.Ranges04
import Unified.Joint104.ScanBasisJ280P0D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry572
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries04[60]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds04[60]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry572
namespace Joint104.Literal.AngularCompletion.Entry572
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280P0D1B0.xs ++ BasisJ280P0D1B32.xs ++ BasisJ280P0D1B64.xs ++ BasisJ280P0D1B96.xs ++ BasisJ280P0D1B128.xs ++ BasisJ280P0D1B160.xs ++ BasisJ280P0D1B192.xs ++ BasisJ280P0D1B224.xs ++ BasisJ280P0D1B256.xs ++ BasisJ280P0D1B288.xs ++ BasisJ280P0D1B320.xs ++ BasisJ280P0D1B352.xs ++ BasisJ280P0D1B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280P0D1B0.proved BasisJ280P0D1B32.proved) BasisJ280P0D1B64.proved) BasisJ280P0D1B96.proved) BasisJ280P0D1B128.proved) BasisJ280P0D1B160.proved) BasisJ280P0D1B192.proved) BasisJ280P0D1B224.proved) BasisJ280P0D1B256.proved) BasisJ280P0D1B288.proved) BasisJ280P0D1B320.proved) BasisJ280P0D1B352.proved) BasisJ280P0D1B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry572

namespace Joint104.Literal.AngularCompletion.Entry572
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(137996361441700413, 7560931525754736)]
def process := scan 0 225 57 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry572

namespace Joint104.Literal.AngularCompletion.Entry572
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
end Joint104.Literal.AngularCompletion.Entry572
namespace Joint104.Literal.AngularCompletion.Entry572
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries04 bounds04 60 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry572

namespace Joint104.Literal.AngularCompletion.Entry573
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries04[61]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds04[61]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry573
namespace Joint104.Literal.AngularCompletion.Entry573
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280P0D1B0.xs ++ BasisJ280P0D1B32.xs ++ BasisJ280P0D1B64.xs ++ BasisJ280P0D1B96.xs ++ BasisJ280P0D1B128.xs ++ BasisJ280P0D1B160.xs ++ BasisJ280P0D1B192.xs ++ BasisJ280P0D1B224.xs ++ BasisJ280P0D1B256.xs ++ BasisJ280P0D1B288.xs ++ BasisJ280P0D1B320.xs ++ BasisJ280P0D1B352.xs ++ BasisJ280P0D1B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280P0D1B0.proved BasisJ280P0D1B32.proved) BasisJ280P0D1B64.proved) BasisJ280P0D1B96.proved) BasisJ280P0D1B128.proved) BasisJ280P0D1B160.proved) BasisJ280P0D1B192.proved) BasisJ280P0D1B224.proved) BasisJ280P0D1B256.proved) BasisJ280P0D1B288.proved) BasisJ280P0D1B320.proved) BasisJ280P0D1B352.proved) BasisJ280P0D1B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry573

namespace Joint104.Literal.AngularCompletion.Entry573
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(77782497562956916, 510587299828494)]
def process := scan 0 226 57 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry573

namespace Joint104.Literal.AngularCompletion.Entry573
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
end Joint104.Literal.AngularCompletion.Entry573
namespace Joint104.Literal.AngularCompletion.Entry573
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries04 bounds04 61 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry573

namespace Joint104.Literal.AngularCompletion.Entry574
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries04[62]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds04[62]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry574
namespace Joint104.Literal.AngularCompletion.Entry574
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280P0D1B0.xs ++ BasisJ280P0D1B32.xs ++ BasisJ280P0D1B64.xs ++ BasisJ280P0D1B96.xs ++ BasisJ280P0D1B128.xs ++ BasisJ280P0D1B160.xs ++ BasisJ280P0D1B192.xs ++ BasisJ280P0D1B224.xs ++ BasisJ280P0D1B256.xs ++ BasisJ280P0D1B288.xs ++ BasisJ280P0D1B320.xs ++ BasisJ280P0D1B352.xs ++ BasisJ280P0D1B384.xs ++ BasisJ280P0D1B416.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280P0D1B0.proved BasisJ280P0D1B32.proved) BasisJ280P0D1B64.proved) BasisJ280P0D1B96.proved) BasisJ280P0D1B128.proved) BasisJ280P0D1B160.proved) BasisJ280P0D1B192.proved) BasisJ280P0D1B224.proved) BasisJ280P0D1B256.proved) BasisJ280P0D1B288.proved) BasisJ280P0D1B320.proved) BasisJ280P0D1B352.proved) BasisJ280P0D1B384.proved) BasisJ280P0D1B416.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry574

namespace Joint104.Literal.AngularCompletion.Entry574
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(88486495385722875, 858908184924892)]
def process := scan 0 226 57 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry574

namespace Joint104.Literal.AngularCompletion.Entry574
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
end Joint104.Literal.AngularCompletion.Entry574
namespace Joint104.Literal.AngularCompletion.Entry574
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries04 bounds04 62 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry574

namespace Joint104.Literal.AngularCompletion.Entry575
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries04[63]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds04[63]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry575
namespace Joint104.Literal.AngularCompletion.Entry575
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280P0D1B0.xs ++ BasisJ280P0D1B32.xs ++ BasisJ280P0D1B64.xs ++ BasisJ280P0D1B96.xs ++ BasisJ280P0D1B128.xs ++ BasisJ280P0D1B160.xs ++ BasisJ280P0D1B192.xs ++ BasisJ280P0D1B224.xs ++ BasisJ280P0D1B256.xs ++ BasisJ280P0D1B288.xs ++ BasisJ280P0D1B320.xs ++ BasisJ280P0D1B352.xs ++ BasisJ280P0D1B384.xs ++ BasisJ280P0D1B416.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280P0D1B0.proved BasisJ280P0D1B32.proved) BasisJ280P0D1B64.proved) BasisJ280P0D1B96.proved) BasisJ280P0D1B128.proved) BasisJ280P0D1B160.proved) BasisJ280P0D1B192.proved) BasisJ280P0D1B224.proved) BasisJ280P0D1B256.proved) BasisJ280P0D1B288.proved) BasisJ280P0D1B320.proved) BasisJ280P0D1B352.proved) BasisJ280P0D1B384.proved) BasisJ280P0D1B416.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry575

namespace Joint104.Literal.AngularCompletion.Entry575
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(117606654541610506, 2790690396147036)]
def process := scan 0 226 57 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry575

namespace Joint104.Literal.AngularCompletion.Entry575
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
end Joint104.Literal.AngularCompletion.Entry575
namespace Joint104.Literal.AngularCompletion.Entry575
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries04 bounds04 63 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry575

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run572 : Run Joint104.Angular.Entries04 Angular.bounds04 60 4 :=
  (chain (chain (one Entry572.correct) (one Entry573.correct)) (chain (one Entry574.correct) (one Entry575.correct)))
#print axioms run572
end Joint104.Literal.AngularCompletion
