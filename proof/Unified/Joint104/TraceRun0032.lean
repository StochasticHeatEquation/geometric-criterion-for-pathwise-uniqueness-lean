import Unified.Joint104.Ranges00
import Unified.Joint104.ScanBasisJ0P0D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry32
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[32]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[32]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry32
namespace Joint104.Literal.AngularCompletion.Entry32
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0P0D1B0.xs ++ BasisJ0P0D1B32.xs ++ BasisJ0P0D1B64.xs ++ BasisJ0P0D1B96.xs ++ BasisJ0P0D1B128.xs ++ BasisJ0P0D1B160.xs ++ BasisJ0P0D1B192.xs ++ BasisJ0P0D1B224.xs ++ BasisJ0P0D1B256.xs ++ BasisJ0P0D1B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0P0D1B0.proved BasisJ0P0D1B32.proved) BasisJ0P0D1B64.proved) BasisJ0P0D1B96.proved) BasisJ0P0D1B128.proved) BasisJ0P0D1B160.proved) BasisJ0P0D1B192.proved) BasisJ0P0D1B224.proved) BasisJ0P0D1B256.proved) BasisJ0P0D1B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry32

namespace Joint104.Literal.AngularCompletion.Entry32
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(137557105153109946, 0)]
def process := scan 0 225 57 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry32

namespace Joint104.Literal.AngularCompletion.Entry32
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
end Joint104.Literal.AngularCompletion.Entry32
namespace Joint104.Literal.AngularCompletion.Entry32
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 32 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry32

namespace Joint104.Literal.AngularCompletion.Entry33
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[33]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[33]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry33
namespace Joint104.Literal.AngularCompletion.Entry33
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0P0D1B0.xs ++ BasisJ0P0D1B32.xs ++ BasisJ0P0D1B64.xs ++ BasisJ0P0D1B96.xs ++ BasisJ0P0D1B128.xs ++ BasisJ0P0D1B160.xs ++ BasisJ0P0D1B192.xs ++ BasisJ0P0D1B224.xs ++ BasisJ0P0D1B256.xs ++ BasisJ0P0D1B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0P0D1B0.proved BasisJ0P0D1B32.proved) BasisJ0P0D1B64.proved) BasisJ0P0D1B96.proved) BasisJ0P0D1B128.proved) BasisJ0P0D1B160.proved) BasisJ0P0D1B192.proved) BasisJ0P0D1B224.proved) BasisJ0P0D1B256.proved) BasisJ0P0D1B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry33

namespace Joint104.Literal.AngularCompletion.Entry33
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(80831703044124208, 0)]
def process := scan 0 226 57 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry33

namespace Joint104.Literal.AngularCompletion.Entry33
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
end Joint104.Literal.AngularCompletion.Entry33
namespace Joint104.Literal.AngularCompletion.Entry33
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 33 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry33

namespace Joint104.Literal.AngularCompletion.Entry34
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[34]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[34]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry34
namespace Joint104.Literal.AngularCompletion.Entry34
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0P0D1B0.xs ++ BasisJ0P0D1B32.xs ++ BasisJ0P0D1B64.xs ++ BasisJ0P0D1B96.xs ++ BasisJ0P0D1B128.xs ++ BasisJ0P0D1B160.xs ++ BasisJ0P0D1B192.xs ++ BasisJ0P0D1B224.xs ++ BasisJ0P0D1B256.xs ++ BasisJ0P0D1B288.xs ++ BasisJ0P0D1B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0P0D1B0.proved BasisJ0P0D1B32.proved) BasisJ0P0D1B64.proved) BasisJ0P0D1B96.proved) BasisJ0P0D1B128.proved) BasisJ0P0D1B160.proved) BasisJ0P0D1B192.proved) BasisJ0P0D1B224.proved) BasisJ0P0D1B256.proved) BasisJ0P0D1B288.proved) BasisJ0P0D1B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry34

namespace Joint104.Literal.AngularCompletion.Entry34
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(96536576589046069, 0)]
def process := scan 0 226 57 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry34

namespace Joint104.Literal.AngularCompletion.Entry34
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
end Joint104.Literal.AngularCompletion.Entry34
namespace Joint104.Literal.AngularCompletion.Entry34
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 34 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry34

namespace Joint104.Literal.AngularCompletion.Entry35
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[35]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[35]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry35
namespace Joint104.Literal.AngularCompletion.Entry35
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0P0D1B0.xs ++ BasisJ0P0D1B32.xs ++ BasisJ0P0D1B64.xs ++ BasisJ0P0D1B96.xs ++ BasisJ0P0D1B128.xs ++ BasisJ0P0D1B160.xs ++ BasisJ0P0D1B192.xs ++ BasisJ0P0D1B224.xs ++ BasisJ0P0D1B256.xs ++ BasisJ0P0D1B288.xs ++ BasisJ0P0D1B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0P0D1B0.proved BasisJ0P0D1B32.proved) BasisJ0P0D1B64.proved) BasisJ0P0D1B96.proved) BasisJ0P0D1B128.proved) BasisJ0P0D1B160.proved) BasisJ0P0D1B192.proved) BasisJ0P0D1B224.proved) BasisJ0P0D1B256.proved) BasisJ0P0D1B288.proved) BasisJ0P0D1B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry35

namespace Joint104.Literal.AngularCompletion.Entry35
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(117116301753143142, 0)]
def process := scan 0 226 57 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry35

namespace Joint104.Literal.AngularCompletion.Entry35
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
end Joint104.Literal.AngularCompletion.Entry35
namespace Joint104.Literal.AngularCompletion.Entry35
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 35 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry35

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run32 : Run Joint104.Angular.Entries00 Angular.bounds00 32 4 :=
  (chain (chain (one Entry32.correct) (one Entry33.correct)) (chain (one Entry34.correct) (one Entry35.correct)))
#print axioms run32
end Joint104.Literal.AngularCompletion
