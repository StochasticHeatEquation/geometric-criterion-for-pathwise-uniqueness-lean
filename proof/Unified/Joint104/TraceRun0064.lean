import Unified.Joint104.Knots110
import Unified.Joint104.Ranges00
import Unified.Joint104.ScanBasisJ110P0D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry64
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[64]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[64]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry64
namespace Joint104.Literal.AngularCompletion.Entry64
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110P0D1B0.xs ++ BasisJ110P0D1B32.xs ++ BasisJ110P0D1B64.xs ++ BasisJ110P0D1B96.xs ++ BasisJ110P0D1B128.xs ++ BasisJ110P0D1B160.xs ++ BasisJ110P0D1B192.xs ++ BasisJ110P0D1B224.xs ++ BasisJ110P0D1B256.xs ++ BasisJ110P0D1B288.xs ++ BasisJ110P0D1B320.xs ++ BasisJ110P0D1B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110P0D1B0.proved BasisJ110P0D1B32.proved) BasisJ110P0D1B64.proved) BasisJ110P0D1B96.proved) BasisJ110P0D1B128.proved) BasisJ110P0D1B160.proved) BasisJ110P0D1B192.proved) BasisJ110P0D1B224.proved) BasisJ110P0D1B256.proved) BasisJ110P0D1B288.proved) BasisJ110P0D1B320.proved) BasisJ110P0D1B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry64

namespace Joint104.Literal.AngularCompletion.Entry64
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(117285522954205879, 470322930304303)]
def process := scan 0 226 57 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry64

namespace Joint104.Literal.AngularCompletion.Entry64
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid110.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots110,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid110.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry64
namespace Joint104.Literal.AngularCompletion.Entry64
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 64 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry64

namespace Joint104.Literal.AngularCompletion.Entry65
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[65]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[65]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry65
namespace Joint104.Literal.AngularCompletion.Entry65
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110P0D1B0.xs ++ BasisJ110P0D1B32.xs ++ BasisJ110P0D1B64.xs ++ BasisJ110P0D1B96.xs ++ BasisJ110P0D1B128.xs ++ BasisJ110P0D1B160.xs ++ BasisJ110P0D1B192.xs ++ BasisJ110P0D1B224.xs ++ BasisJ110P0D1B256.xs ++ BasisJ110P0D1B288.xs ++ BasisJ110P0D1B320.xs ++ BasisJ110P0D1B352.xs ++ BasisJ110P0D1B384.xs ++ BasisJ110P0D1B416.xs ++ BasisJ110P0D1B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110P0D1B0.proved BasisJ110P0D1B32.proved) BasisJ110P0D1B64.proved) BasisJ110P0D1B96.proved) BasisJ110P0D1B128.proved) BasisJ110P0D1B160.proved) BasisJ110P0D1B192.proved) BasisJ110P0D1B224.proved) BasisJ110P0D1B256.proved) BasisJ110P0D1B288.proved) BasisJ110P0D1B320.proved) BasisJ110P0D1B352.proved) BasisJ110P0D1B384.proved) BasisJ110P0D1B416.proved) BasisJ110P0D1B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry65

namespace Joint104.Literal.AngularCompletion.Entry65
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(2019574225435967, 1393957475263108)]
def process := scan 0 232 51 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 232 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 232 := both.1
theorem last : terminal angle 232 51 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry65

namespace Joint104.Literal.AngularCompletion.Entry65
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid110.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots110,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid110.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry65
namespace Joint104.Literal.AngularCompletion.Entry65
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 65 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry65

namespace Joint104.Literal.AngularCompletion.Entry66
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[66]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[66]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry66
namespace Joint104.Literal.AngularCompletion.Entry66
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110P0D1B0.xs ++ BasisJ110P0D1B32.xs ++ BasisJ110P0D1B64.xs ++ BasisJ110P0D1B96.xs ++ BasisJ110P0D1B128.xs ++ BasisJ110P0D1B160.xs ++ BasisJ110P0D1B192.xs ++ BasisJ110P0D1B224.xs ++ BasisJ110P0D1B256.xs ++ BasisJ110P0D1B288.xs ++ BasisJ110P0D1B320.xs ++ BasisJ110P0D1B352.xs ++ BasisJ110P0D1B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110P0D1B0.proved BasisJ110P0D1B32.proved) BasisJ110P0D1B64.proved) BasisJ110P0D1B96.proved) BasisJ110P0D1B128.proved) BasisJ110P0D1B160.proved) BasisJ110P0D1B192.proved) BasisJ110P0D1B224.proved) BasisJ110P0D1B256.proved) BasisJ110P0D1B288.proved) BasisJ110P0D1B320.proved) BasisJ110P0D1B352.proved) BasisJ110P0D1B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry66

namespace Joint104.Literal.AngularCompletion.Entry66
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(5206390415895931, 24373640889520)]
def process := scan 0 230 53 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 230 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 230 := both.1
theorem last : terminal angle 230 53 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry66

namespace Joint104.Literal.AngularCompletion.Entry66
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid110.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots110,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid110.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry66
namespace Joint104.Literal.AngularCompletion.Entry66
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 66 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry66

namespace Joint104.Literal.AngularCompletion.Entry67
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[67]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[67]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry67
namespace Joint104.Literal.AngularCompletion.Entry67
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110P0D1B0.xs ++ BasisJ110P0D1B32.xs ++ BasisJ110P0D1B64.xs ++ BasisJ110P0D1B96.xs ++ BasisJ110P0D1B128.xs ++ BasisJ110P0D1B160.xs ++ BasisJ110P0D1B192.xs ++ BasisJ110P0D1B224.xs ++ BasisJ110P0D1B256.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110P0D1B0.proved BasisJ110P0D1B32.proved) BasisJ110P0D1B64.proved) BasisJ110P0D1B96.proved) BasisJ110P0D1B128.proved) BasisJ110P0D1B160.proved) BasisJ110P0D1B192.proved) BasisJ110P0D1B224.proved) BasisJ110P0D1B256.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry67

namespace Joint104.Literal.AngularCompletion.Entry67
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(97223344516627759, 121943174508493)]
def process := scan 0 225 57 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry67

namespace Joint104.Literal.AngularCompletion.Entry67
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid110.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots110,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid110.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry67
namespace Joint104.Literal.AngularCompletion.Entry67
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 67 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry67

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run64 : Run Joint104.Angular.Entries00 Angular.bounds00 64 4 :=
  (chain (chain (one Entry64.correct) (one Entry65.correct)) (chain (one Entry66.correct) (one Entry67.correct)))
#print axioms run64
end Joint104.Literal.AngularCompletion
