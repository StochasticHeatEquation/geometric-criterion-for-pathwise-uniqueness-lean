import Unified.Joint104.Ranges00
import Unified.Joint104.ScanBasisJ0P0D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry40
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[40]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[40]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry40
namespace Joint104.Literal.AngularCompletion.Entry40
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0P0D1B0.xs ++ BasisJ0P0D1B32.xs ++ BasisJ0P0D1B64.xs ++ BasisJ0P0D1B96.xs ++ BasisJ0P0D1B128.xs ++ BasisJ0P0D1B160.xs ++ BasisJ0P0D1B192.xs ++ BasisJ0P0D1B224.xs ++ BasisJ0P0D1B256.xs ++ BasisJ0P0D1B288.xs ++ BasisJ0P0D1B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0P0D1B0.proved BasisJ0P0D1B32.proved) BasisJ0P0D1B64.proved) BasisJ0P0D1B96.proved) BasisJ0P0D1B128.proved) BasisJ0P0D1B160.proved) BasisJ0P0D1B192.proved) BasisJ0P0D1B224.proved) BasisJ0P0D1B256.proved) BasisJ0P0D1B288.proved) BasisJ0P0D1B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry40

namespace Joint104.Literal.AngularCompletion.Entry40
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(107791267672532571, 0)]
def process := scan 0 226 57 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry40

namespace Joint104.Literal.AngularCompletion.Entry40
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
end Joint104.Literal.AngularCompletion.Entry40
namespace Joint104.Literal.AngularCompletion.Entry40
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 40 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry40

namespace Joint104.Literal.AngularCompletion.Entry41
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[41]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[41]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry41
namespace Joint104.Literal.AngularCompletion.Entry41
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0P0D1B0.xs ++ BasisJ0P0D1B32.xs ++ BasisJ0P0D1B64.xs ++ BasisJ0P0D1B96.xs ++ BasisJ0P0D1B128.xs ++ BasisJ0P0D1B160.xs ++ BasisJ0P0D1B192.xs ++ BasisJ0P0D1B224.xs ++ BasisJ0P0D1B256.xs ++ BasisJ0P0D1B288.xs ++ BasisJ0P0D1B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0P0D1B0.proved BasisJ0P0D1B32.proved) BasisJ0P0D1B64.proved) BasisJ0P0D1B96.proved) BasisJ0P0D1B128.proved) BasisJ0P0D1B160.proved) BasisJ0P0D1B192.proved) BasisJ0P0D1B224.proved) BasisJ0P0D1B256.proved) BasisJ0P0D1B288.proved) BasisJ0P0D1B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry41

namespace Joint104.Literal.AngularCompletion.Entry41
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(133967232276752140, 0)]
def process := scan 0 226 57 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry41

namespace Joint104.Literal.AngularCompletion.Entry41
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
end Joint104.Literal.AngularCompletion.Entry41
namespace Joint104.Literal.AngularCompletion.Entry41
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 41 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry41

namespace Joint104.Literal.AngularCompletion.Entry42
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[42]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[42]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry42
namespace Joint104.Literal.AngularCompletion.Entry42
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0P0D1B0.xs ++ BasisJ0P0D1B32.xs ++ BasisJ0P0D1B64.xs ++ BasisJ0P0D1B96.xs ++ BasisJ0P0D1B128.xs ++ BasisJ0P0D1B160.xs ++ BasisJ0P0D1B192.xs ++ BasisJ0P0D1B224.xs ++ BasisJ0P0D1B256.xs ++ BasisJ0P0D1B288.xs ++ BasisJ0P0D1B320.xs ++ BasisJ0P0D1B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0P0D1B0.proved BasisJ0P0D1B32.proved) BasisJ0P0D1B64.proved) BasisJ0P0D1B96.proved) BasisJ0P0D1B128.proved) BasisJ0P0D1B160.proved) BasisJ0P0D1B192.proved) BasisJ0P0D1B224.proved) BasisJ0P0D1B256.proved) BasisJ0P0D1B288.proved) BasisJ0P0D1B320.proved) BasisJ0P0D1B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry42

namespace Joint104.Literal.AngularCompletion.Entry42
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(84722520507432357, 0)]
def process := scan 0 227 57 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry42

namespace Joint104.Literal.AngularCompletion.Entry42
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
end Joint104.Literal.AngularCompletion.Entry42
namespace Joint104.Literal.AngularCompletion.Entry42
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 42 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry42

namespace Joint104.Literal.AngularCompletion.Entry43
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[43]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[43]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry43
namespace Joint104.Literal.AngularCompletion.Entry43
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0P0D1B0.xs ++ BasisJ0P0D1B32.xs ++ BasisJ0P0D1B64.xs ++ BasisJ0P0D1B96.xs ++ BasisJ0P0D1B128.xs ++ BasisJ0P0D1B160.xs ++ BasisJ0P0D1B192.xs ++ BasisJ0P0D1B224.xs ++ BasisJ0P0D1B256.xs ++ BasisJ0P0D1B288.xs ++ BasisJ0P0D1B320.xs ++ BasisJ0P0D1B352.xs ++ BasisJ0P0D1B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0P0D1B0.proved BasisJ0P0D1B32.proved) BasisJ0P0D1B64.proved) BasisJ0P0D1B96.proved) BasisJ0P0D1B128.proved) BasisJ0P0D1B160.proved) BasisJ0P0D1B192.proved) BasisJ0P0D1B224.proved) BasisJ0P0D1B256.proved) BasisJ0P0D1B288.proved) BasisJ0P0D1B320.proved) BasisJ0P0D1B352.proved) BasisJ0P0D1B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry43

namespace Joint104.Literal.AngularCompletion.Entry43
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(133113291235726069, 0)]
def process := scan 0 227 57 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry43

namespace Joint104.Literal.AngularCompletion.Entry43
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
end Joint104.Literal.AngularCompletion.Entry43
namespace Joint104.Literal.AngularCompletion.Entry43
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 43 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry43

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run40 : Run Joint104.Angular.Entries00 Angular.bounds00 40 4 :=
  (chain (chain (one Entry40.correct) (one Entry41.correct)) (chain (one Entry42.correct) (one Entry43.correct)))
#print axioms run40
end Joint104.Literal.AngularCompletion
