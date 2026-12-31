import Unified.Joint104.Knots315
import Unified.Joint104.Ranges07
import Unified.Joint104.ScanBasisJ315P0D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry996
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries07[100]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds07[100]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry996
namespace Joint104.Literal.AngularCompletion.Entry996
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315P0D1B0.xs ++ BasisJ315P0D1B32.xs ++ BasisJ315P0D1B64.xs ++ BasisJ315P0D1B96.xs ++ BasisJ315P0D1B128.xs ++ BasisJ315P0D1B160.xs ++ BasisJ315P0D1B192.xs ++ BasisJ315P0D1B224.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315P0D1B0.proved BasisJ315P0D1B32.proved) BasisJ315P0D1B64.proved) BasisJ315P0D1B96.proved) BasisJ315P0D1B128.proved) BasisJ315P0D1B160.proved) BasisJ315P0D1B192.proved) BasisJ315P0D1B224.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry996

namespace Joint104.Literal.AngularCompletion.Entry996
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(72057630551976318, 568385640310692)]
def process := scan 0 225 57 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry996

namespace Joint104.Literal.AngularCompletion.Entry996
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid315.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots315,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid315.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry996
namespace Joint104.Literal.AngularCompletion.Entry996
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries07 bounds07 100 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry996

namespace Joint104.Literal.AngularCompletion.Entry997
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries07[101]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds07[101]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry997
namespace Joint104.Literal.AngularCompletion.Entry997
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315P0D1B0.xs ++ BasisJ315P0D1B32.xs ++ BasisJ315P0D1B64.xs ++ BasisJ315P0D1B96.xs ++ BasisJ315P0D1B128.xs ++ BasisJ315P0D1B160.xs ++ BasisJ315P0D1B192.xs ++ BasisJ315P0D1B224.xs ++ BasisJ315P0D1B256.xs ++ BasisJ315P0D1B288.xs ++ BasisJ315P0D1B320.xs ++ BasisJ315P0D1B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315P0D1B0.proved BasisJ315P0D1B32.proved) BasisJ315P0D1B64.proved) BasisJ315P0D1B96.proved) BasisJ315P0D1B128.proved) BasisJ315P0D1B160.proved) BasisJ315P0D1B192.proved) BasisJ315P0D1B224.proved) BasisJ315P0D1B256.proved) BasisJ315P0D1B288.proved) BasisJ315P0D1B320.proved) BasisJ315P0D1B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry997

namespace Joint104.Literal.AngularCompletion.Entry997
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(102117051011494975, 3010311725692696)]
def process := scan 0 225 57 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry997

namespace Joint104.Literal.AngularCompletion.Entry997
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid315.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots315,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid315.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry997
namespace Joint104.Literal.AngularCompletion.Entry997
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries07 bounds07 101 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry997

namespace Joint104.Literal.AngularCompletion.Entry998
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries07[102]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds07[102]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry998
namespace Joint104.Literal.AngularCompletion.Entry998
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315P0D1B0.xs ++ BasisJ315P0D1B32.xs ++ BasisJ315P0D1B64.xs ++ BasisJ315P0D1B96.xs ++ BasisJ315P0D1B128.xs ++ BasisJ315P0D1B160.xs ++ BasisJ315P0D1B192.xs ++ BasisJ315P0D1B224.xs ++ BasisJ315P0D1B256.xs ++ BasisJ315P0D1B288.xs ++ BasisJ315P0D1B320.xs ++ BasisJ315P0D1B352.xs ++ BasisJ315P0D1B384.xs ++ BasisJ315P0D1B416.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315P0D1B0.proved BasisJ315P0D1B32.proved) BasisJ315P0D1B64.proved) BasisJ315P0D1B96.proved) BasisJ315P0D1B128.proved) BasisJ315P0D1B160.proved) BasisJ315P0D1B192.proved) BasisJ315P0D1B224.proved) BasisJ315P0D1B256.proved) BasisJ315P0D1B288.proved) BasisJ315P0D1B320.proved) BasisJ315P0D1B352.proved) BasisJ315P0D1B384.proved) BasisJ315P0D1B416.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry998

namespace Joint104.Literal.AngularCompletion.Entry998
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(98698000322681863, 1720780647049773)]
def process := scan 0 226 57 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry998

namespace Joint104.Literal.AngularCompletion.Entry998
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid315.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots315,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid315.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry998
namespace Joint104.Literal.AngularCompletion.Entry998
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries07 bounds07 102 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry998

namespace Joint104.Literal.AngularCompletion.Entry999
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries07[103]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds07[103]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry999
namespace Joint104.Literal.AngularCompletion.Entry999
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315P0D1B0.xs ++ BasisJ315P0D1B32.xs ++ BasisJ315P0D1B64.xs ++ BasisJ315P0D1B96.xs ++ BasisJ315P0D1B128.xs ++ BasisJ315P0D1B160.xs ++ BasisJ315P0D1B192.xs ++ BasisJ315P0D1B224.xs ++ BasisJ315P0D1B256.xs ++ BasisJ315P0D1B288.xs ++ BasisJ315P0D1B320.xs ++ BasisJ315P0D1B352.xs ++ BasisJ315P0D1B384.xs ++ BasisJ315P0D1B416.xs ++ BasisJ315P0D1B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315P0D1B0.proved BasisJ315P0D1B32.proved) BasisJ315P0D1B64.proved) BasisJ315P0D1B96.proved) BasisJ315P0D1B128.proved) BasisJ315P0D1B160.proved) BasisJ315P0D1B192.proved) BasisJ315P0D1B224.proved) BasisJ315P0D1B256.proved) BasisJ315P0D1B288.proved) BasisJ315P0D1B320.proved) BasisJ315P0D1B352.proved) BasisJ315P0D1B384.proved) BasisJ315P0D1B416.proved) BasisJ315P0D1B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry999

namespace Joint104.Literal.AngularCompletion.Entry999
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(113446828554846944, 2903101823300231)]
def process := scan 0 226 57 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry999

namespace Joint104.Literal.AngularCompletion.Entry999
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid315.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots315,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid315.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry999
namespace Joint104.Literal.AngularCompletion.Entry999
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries07 bounds07 103 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry999

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run996 : Run Joint104.Angular.Entries07 Angular.bounds07 100 4 :=
  (chain (chain (one Entry996.correct) (one Entry997.correct)) (chain (one Entry998.correct) (one Entry999.correct)))
#print axioms run996
end Joint104.Literal.AngularCompletion
