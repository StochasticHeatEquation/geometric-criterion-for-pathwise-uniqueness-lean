import Unified.Joint104.Ranges00
import Unified.Joint104.ScanBasisJ0N19D25At0
import Unified.Joint104.ScanBasisJ0P0D1At0
import Unified.Joint104.ScanBasisJ0P7D10At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry24
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[24]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[24]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry24
namespace Joint104.Literal.AngularCompletion.Entry24
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0N19D25B0.xs ++ BasisJ0N19D25B32.xs ++ BasisJ0N19D25B64.xs ++ BasisJ0N19D25B96.xs ++ BasisJ0N19D25B128.xs ++ BasisJ0N19D25B160.xs ++ BasisJ0N19D25B192.xs ++ BasisJ0N19D25B224.xs ++ BasisJ0N19D25B256.xs ++ BasisJ0N19D25B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0N19D25B0.proved BasisJ0N19D25B32.proved) BasisJ0N19D25B64.proved) BasisJ0N19D25B96.proved) BasisJ0N19D25B128.proved) BasisJ0N19D25B160.proved) BasisJ0N19D25B192.proved) BasisJ0N19D25B224.proved) BasisJ0N19D25B256.proved) BasisJ0N19D25B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry24

namespace Joint104.Literal.AngularCompletion.Entry24
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(135109397543195124, 0)]
def process := scan 0 225 57 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry24

namespace Joint104.Literal.AngularCompletion.Entry24
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent (fun _ => 0) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun h => False.elim ((by decide +kernel : ¬ 0 < angle.j) h),?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) (fun _ => 0)
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry24
namespace Joint104.Literal.AngularCompletion.Entry24
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 24 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry24

namespace Joint104.Literal.AngularCompletion.Entry25
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[25]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[25]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry25
namespace Joint104.Literal.AngularCompletion.Entry25
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0N19D25B0.xs ++ BasisJ0N19D25B32.xs ++ BasisJ0N19D25B64.xs ++ BasisJ0N19D25B96.xs ++ BasisJ0N19D25B128.xs ++ BasisJ0N19D25B160.xs ++ BasisJ0N19D25B192.xs ++ BasisJ0N19D25B224.xs ++ BasisJ0N19D25B256.xs ++ BasisJ0N19D25B288.xs ++ BasisJ0N19D25B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0N19D25B0.proved BasisJ0N19D25B32.proved) BasisJ0N19D25B64.proved) BasisJ0N19D25B96.proved) BasisJ0N19D25B128.proved) BasisJ0N19D25B160.proved) BasisJ0N19D25B192.proved) BasisJ0N19D25B224.proved) BasisJ0N19D25B256.proved) BasisJ0N19D25B288.proved) BasisJ0N19D25B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry25

namespace Joint104.Literal.AngularCompletion.Entry25
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(96221110742420229, 0)]
def process := scan 0 226 57 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry25

namespace Joint104.Literal.AngularCompletion.Entry25
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent (fun _ => 0) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun h => False.elim ((by decide +kernel : ¬ 0 < angle.j) h),?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) (fun _ => 0)
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry25
namespace Joint104.Literal.AngularCompletion.Entry25
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 25 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry25

namespace Joint104.Literal.AngularCompletion.Entry26
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[26]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[26]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry26
namespace Joint104.Literal.AngularCompletion.Entry26
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0P0D1B0.xs ++ BasisJ0P0D1B32.xs ++ BasisJ0P0D1B64.xs ++ BasisJ0P0D1B96.xs ++ BasisJ0P0D1B128.xs ++ BasisJ0P0D1B160.xs ++ BasisJ0P0D1B192.xs ++ BasisJ0P0D1B224.xs ++ BasisJ0P0D1B256.xs ++ BasisJ0P0D1B288.xs ++ BasisJ0P0D1B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0P0D1B0.proved BasisJ0P0D1B32.proved) BasisJ0P0D1B64.proved) BasisJ0P0D1B96.proved) BasisJ0P0D1B128.proved) BasisJ0P0D1B160.proved) BasisJ0P0D1B192.proved) BasisJ0P0D1B224.proved) BasisJ0P0D1B256.proved) BasisJ0P0D1B288.proved) BasisJ0P0D1B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry26

namespace Joint104.Literal.AngularCompletion.Entry26
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(74612600594052985, 0)]
def process := scan 0 227 57 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry26

namespace Joint104.Literal.AngularCompletion.Entry26
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent (fun _ => 0) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun h => False.elim ((by decide +kernel : ¬ 0 < angle.j) h),?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) (fun _ => 0)
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry26
namespace Joint104.Literal.AngularCompletion.Entry26
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 26 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry26

namespace Joint104.Literal.AngularCompletion.Entry27
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[27]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[27]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry27
namespace Joint104.Literal.AngularCompletion.Entry27
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0P7D10B0.xs ++ BasisJ0P7D10B32.xs ++ BasisJ0P7D10B64.xs ++ BasisJ0P7D10B96.xs ++ BasisJ0P7D10B128.xs ++ BasisJ0P7D10B160.xs ++ BasisJ0P7D10B192.xs ++ BasisJ0P7D10B224.xs ++ BasisJ0P7D10B256.xs ++ BasisJ0P7D10B288.xs ++ BasisJ0P7D10B320.xs ++ BasisJ0P7D10B352.xs ++ BasisJ0P7D10B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0P7D10B0.proved BasisJ0P7D10B32.proved) BasisJ0P7D10B64.proved) BasisJ0P7D10B96.proved) BasisJ0P7D10B128.proved) BasisJ0P7D10B160.proved) BasisJ0P7D10B192.proved) BasisJ0P7D10B224.proved) BasisJ0P7D10B256.proved) BasisJ0P7D10B288.proved) BasisJ0P7D10B320.proved) BasisJ0P7D10B352.proved) BasisJ0P7D10B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry27

namespace Joint104.Literal.AngularCompletion.Entry27
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(9578875317468456, 0)]
def process := scan 0 230 54 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 230 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 230 := both.1
theorem last : terminal angle 230 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry27

namespace Joint104.Literal.AngularCompletion.Entry27
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent (fun _ => 0) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun h => False.elim ((by decide +kernel : ¬ 0 < angle.j) h),?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) (fun _ => 0)
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry27
namespace Joint104.Literal.AngularCompletion.Entry27
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 27 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry27

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run24 : Run Joint104.Angular.Entries00 Angular.bounds00 24 4 :=
  (chain (chain (one Entry24.correct) (one Entry25.correct)) (chain (one Entry26.correct) (one Entry27.correct)))
#print axioms run24
end Joint104.Literal.AngularCompletion
