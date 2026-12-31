import Unified.Joint104.Ranges00
import Unified.Joint104.ScanBasisJ0N11D20At0
import Unified.Joint104.ScanBasisJ0N13D20At0
import Unified.Joint104.ScanBasisJ0P9D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry20
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[20]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[20]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry20
namespace Joint104.Literal.AngularCompletion.Entry20
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0P9D1B0.xs ++ BasisJ0P9D1B32.xs ++ BasisJ0P9D1B64.xs ++ BasisJ0P9D1B96.xs ++ BasisJ0P9D1B128.xs ++ BasisJ0P9D1B160.xs ++ BasisJ0P9D1B192.xs ++ BasisJ0P9D1B224.xs ++ BasisJ0P9D1B256.xs ++ BasisJ0P9D1B288.xs ++ BasisJ0P9D1B320.xs ++ BasisJ0P9D1B352.xs ++ BasisJ0P9D1B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0P9D1B0.proved BasisJ0P9D1B32.proved) BasisJ0P9D1B64.proved) BasisJ0P9D1B96.proved) BasisJ0P9D1B128.proved) BasisJ0P9D1B160.proved) BasisJ0P9D1B192.proved) BasisJ0P9D1B224.proved) BasisJ0P9D1B256.proved) BasisJ0P9D1B288.proved) BasisJ0P9D1B320.proved) BasisJ0P9D1B352.proved) BasisJ0P9D1B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry20

namespace Joint104.Literal.AngularCompletion.Entry20
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(1837231923071256, 0)]
def process := scan 0 231 51 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 231 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 231 := both.1
theorem last : terminal angle 231 51 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry20

namespace Joint104.Literal.AngularCompletion.Entry20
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
end Joint104.Literal.AngularCompletion.Entry20
namespace Joint104.Literal.AngularCompletion.Entry20
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 20 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry20

namespace Joint104.Literal.AngularCompletion.Entry21
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[21]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[21]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry21
namespace Joint104.Literal.AngularCompletion.Entry21
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0N11D20B0.xs ++ BasisJ0N11D20B32.xs ++ BasisJ0N11D20B64.xs ++ BasisJ0N11D20B96.xs ++ BasisJ0N11D20B128.xs ++ BasisJ0N11D20B160.xs ++ BasisJ0N11D20B192.xs ++ BasisJ0N11D20B224.xs ++ BasisJ0N11D20B256.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0N11D20B0.proved BasisJ0N11D20B32.proved) BasisJ0N11D20B64.proved) BasisJ0N11D20B96.proved) BasisJ0N11D20B128.proved) BasisJ0N11D20B160.proved) BasisJ0N11D20B192.proved) BasisJ0N11D20B224.proved) BasisJ0N11D20B256.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry21

namespace Joint104.Literal.AngularCompletion.Entry21
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(80064421336342354, 0)]
def process := scan 0 226 57 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry21

namespace Joint104.Literal.AngularCompletion.Entry21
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
end Joint104.Literal.AngularCompletion.Entry21
namespace Joint104.Literal.AngularCompletion.Entry21
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 21 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry21

namespace Joint104.Literal.AngularCompletion.Entry22
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[22]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[22]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry22
namespace Joint104.Literal.AngularCompletion.Entry22
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0N11D20B0.xs ++ BasisJ0N11D20B32.xs ++ BasisJ0N11D20B64.xs ++ BasisJ0N11D20B96.xs ++ BasisJ0N11D20B128.xs ++ BasisJ0N11D20B160.xs ++ BasisJ0N11D20B192.xs ++ BasisJ0N11D20B224.xs ++ BasisJ0N11D20B256.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0N11D20B0.proved BasisJ0N11D20B32.proved) BasisJ0N11D20B64.proved) BasisJ0N11D20B96.proved) BasisJ0N11D20B128.proved) BasisJ0N11D20B160.proved) BasisJ0N11D20B192.proved) BasisJ0N11D20B224.proved) BasisJ0N11D20B256.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry22

namespace Joint104.Literal.AngularCompletion.Entry22
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(74374761264152490, 0)]
def process := scan 0 225 57 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry22

namespace Joint104.Literal.AngularCompletion.Entry22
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
end Joint104.Literal.AngularCompletion.Entry22
namespace Joint104.Literal.AngularCompletion.Entry22
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 22 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry22

namespace Joint104.Literal.AngularCompletion.Entry23
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[23]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[23]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry23
namespace Joint104.Literal.AngularCompletion.Entry23
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0N13D20B0.xs ++ BasisJ0N13D20B32.xs ++ BasisJ0N13D20B64.xs ++ BasisJ0N13D20B96.xs ++ BasisJ0N13D20B128.xs ++ BasisJ0N13D20B160.xs ++ BasisJ0N13D20B192.xs ++ BasisJ0N13D20B224.xs ++ BasisJ0N13D20B256.xs ++ BasisJ0N13D20B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0N13D20B0.proved BasisJ0N13D20B32.proved) BasisJ0N13D20B64.proved) BasisJ0N13D20B96.proved) BasisJ0N13D20B128.proved) BasisJ0N13D20B160.proved) BasisJ0N13D20B192.proved) BasisJ0N13D20B224.proved) BasisJ0N13D20B256.proved) BasisJ0N13D20B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry23

namespace Joint104.Literal.AngularCompletion.Entry23
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(75504756927082664, 0)]
def process := scan 0 226 57 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry23

namespace Joint104.Literal.AngularCompletion.Entry23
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
end Joint104.Literal.AngularCompletion.Entry23
namespace Joint104.Literal.AngularCompletion.Entry23
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 23 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry23

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run20 : Run Joint104.Angular.Entries00 Angular.bounds00 20 4 :=
  (chain (chain (one Entry20.correct) (one Entry21.correct)) (chain (one Entry22.correct) (one Entry23.correct)))
#print axioms run20
end Joint104.Literal.AngularCompletion
