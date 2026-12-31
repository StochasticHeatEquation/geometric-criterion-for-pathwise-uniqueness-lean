import Unified.Joint104.Knots372
import Unified.Joint104.Ranges13
import Unified.Joint104.ScanBasisJ372P0D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1684
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries13[20]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds13[20]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1684
namespace Joint104.Literal.AngularCompletion.Entry1684
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ372P0D1B0.xs ++ BasisJ372P0D1B32.xs ++ BasisJ372P0D1B64.xs ++ BasisJ372P0D1B96.xs ++ BasisJ372P0D1B128.xs ++ BasisJ372P0D1B160.xs ++ BasisJ372P0D1B192.xs ++ BasisJ372P0D1B224.xs ++ BasisJ372P0D1B256.xs ++ BasisJ372P0D1B288.xs ++ BasisJ372P0D1B320.xs ++ BasisJ372P0D1B352.xs ++ BasisJ372P0D1B384.xs ++ BasisJ372P0D1B416.xs ++ BasisJ372P0D1B448.xs ++ BasisJ372P0D1B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ372P0D1B0.proved BasisJ372P0D1B32.proved) BasisJ372P0D1B64.proved) BasisJ372P0D1B96.proved) BasisJ372P0D1B128.proved) BasisJ372P0D1B160.proved) BasisJ372P0D1B192.proved) BasisJ372P0D1B224.proved) BasisJ372P0D1B256.proved) BasisJ372P0D1B288.proved) BasisJ372P0D1B320.proved) BasisJ372P0D1B352.proved) BasisJ372P0D1B384.proved) BasisJ372P0D1B416.proved) BasisJ372P0D1B448.proved) BasisJ372P0D1B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1684

namespace Joint104.Literal.AngularCompletion.Entry1684
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(111615939213030272, 3571954023150273)]
def process := scan 0 226 57 points grid372.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1684

namespace Joint104.Literal.AngularCompletion.Entry1684
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid372.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots372,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid372.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1684
namespace Joint104.Literal.AngularCompletion.Entry1684
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries13 bounds13 20 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1684

namespace Joint104.Literal.AngularCompletion.Entry1685
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries13[21]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds13[21]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1685
namespace Joint104.Literal.AngularCompletion.Entry1685
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ372P0D1B0.xs ++ BasisJ372P0D1B32.xs ++ BasisJ372P0D1B64.xs ++ BasisJ372P0D1B96.xs ++ BasisJ372P0D1B128.xs ++ BasisJ372P0D1B160.xs ++ BasisJ372P0D1B192.xs ++ BasisJ372P0D1B224.xs ++ BasisJ372P0D1B256.xs ++ BasisJ372P0D1B288.xs ++ BasisJ372P0D1B320.xs ++ BasisJ372P0D1B352.xs ++ BasisJ372P0D1B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ372P0D1B0.proved BasisJ372P0D1B32.proved) BasisJ372P0D1B64.proved) BasisJ372P0D1B96.proved) BasisJ372P0D1B128.proved) BasisJ372P0D1B160.proved) BasisJ372P0D1B192.proved) BasisJ372P0D1B224.proved) BasisJ372P0D1B256.proved) BasisJ372P0D1B288.proved) BasisJ372P0D1B320.proved) BasisJ372P0D1B352.proved) BasisJ372P0D1B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1685

namespace Joint104.Literal.AngularCompletion.Entry1685
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(28823061812776844, 6387181496977450)]
def process := scan 0 227 55 points grid372.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1685

namespace Joint104.Literal.AngularCompletion.Entry1685
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid372.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots372,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid372.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1685
namespace Joint104.Literal.AngularCompletion.Entry1685
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries13 bounds13 21 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1685

namespace Joint104.Literal.AngularCompletion.Entry1686
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries13[22]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds13[22]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1686
namespace Joint104.Literal.AngularCompletion.Entry1686
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ372P0D1B0.xs ++ BasisJ372P0D1B32.xs ++ BasisJ372P0D1B64.xs ++ BasisJ372P0D1B96.xs ++ BasisJ372P0D1B128.xs ++ BasisJ372P0D1B160.xs ++ BasisJ372P0D1B192.xs ++ BasisJ372P0D1B224.xs ++ BasisJ372P0D1B256.xs ++ BasisJ372P0D1B288.xs ++ BasisJ372P0D1B320.xs ++ BasisJ372P0D1B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ372P0D1B0.proved BasisJ372P0D1B32.proved) BasisJ372P0D1B64.proved) BasisJ372P0D1B96.proved) BasisJ372P0D1B128.proved) BasisJ372P0D1B160.proved) BasisJ372P0D1B192.proved) BasisJ372P0D1B224.proved) BasisJ372P0D1B256.proved) BasisJ372P0D1B288.proved) BasisJ372P0D1B320.proved) BasisJ372P0D1B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1686

namespace Joint104.Literal.AngularCompletion.Entry1686
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(57646149882607531, 5092720763500324)]
def process := scan 0 226 56 points grid372.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 56 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1686

namespace Joint104.Literal.AngularCompletion.Entry1686
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid372.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots372,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid372.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1686
namespace Joint104.Literal.AngularCompletion.Entry1686
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries13 bounds13 22 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1686

namespace Joint104.Literal.AngularCompletion.Entry1687
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries13[23]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds13[23]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1687
namespace Joint104.Literal.AngularCompletion.Entry1687
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ372P0D1B0.xs ++ BasisJ372P0D1B32.xs ++ BasisJ372P0D1B64.xs ++ BasisJ372P0D1B96.xs ++ BasisJ372P0D1B128.xs ++ BasisJ372P0D1B160.xs ++ BasisJ372P0D1B192.xs ++ BasisJ372P0D1B224.xs ++ BasisJ372P0D1B256.xs ++ BasisJ372P0D1B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ372P0D1B0.proved BasisJ372P0D1B32.proved) BasisJ372P0D1B64.proved) BasisJ372P0D1B96.proved) BasisJ372P0D1B128.proved) BasisJ372P0D1B160.proved) BasisJ372P0D1B192.proved) BasisJ372P0D1B224.proved) BasisJ372P0D1B256.proved) BasisJ372P0D1B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1687

namespace Joint104.Literal.AngularCompletion.Entry1687
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(57646184273045688, 4246101758885480)]
def process := scan 0 226 56 points grid372.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 56 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1687

namespace Joint104.Literal.AngularCompletion.Entry1687
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid372.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots372,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid372.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1687
namespace Joint104.Literal.AngularCompletion.Entry1687
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries13 bounds13 23 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1687

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1684 : Run Joint104.Angular.Entries13 Angular.bounds13 20 4 :=
  (chain (chain (one Entry1684.correct) (one Entry1685.correct)) (chain (one Entry1686.correct) (one Entry1687.correct)))
#print axioms run1684
end Joint104.Literal.AngularCompletion
