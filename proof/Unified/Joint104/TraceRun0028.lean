import Unified.Joint104.Ranges00
import Unified.Joint104.ScanBasisJ0N13D20At0
import Unified.Joint104.ScanBasisJ0N19D25At0
import Unified.Joint104.ScanBasisJ0P7D10At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry28
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[28]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[28]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry28
namespace Joint104.Literal.AngularCompletion.Entry28
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0N13D20B0.xs ++ BasisJ0N13D20B32.xs ++ BasisJ0N13D20B64.xs ++ BasisJ0N13D20B96.xs ++ BasisJ0N13D20B128.xs ++ BasisJ0N13D20B160.xs ++ BasisJ0N13D20B192.xs ++ BasisJ0N13D20B224.xs ++ BasisJ0N13D20B256.xs ++ BasisJ0N13D20B288.xs ++ BasisJ0N13D20B320.xs ++ BasisJ0N13D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0N13D20B0.proved BasisJ0N13D20B32.proved) BasisJ0N13D20B64.proved) BasisJ0N13D20B96.proved) BasisJ0N13D20B128.proved) BasisJ0N13D20B160.proved) BasisJ0N13D20B192.proved) BasisJ0N13D20B224.proved) BasisJ0N13D20B256.proved) BasisJ0N13D20B288.proved) BasisJ0N13D20B320.proved) BasisJ0N13D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry28

namespace Joint104.Literal.AngularCompletion.Entry28
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(87720362352501437, 0)]
def process := scan 0 227 57 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry28

namespace Joint104.Literal.AngularCompletion.Entry28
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
end Joint104.Literal.AngularCompletion.Entry28
namespace Joint104.Literal.AngularCompletion.Entry28
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 28 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry28

namespace Joint104.Literal.AngularCompletion.Entry29
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[29]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[29]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry29
namespace Joint104.Literal.AngularCompletion.Entry29
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0N19D25B0.xs ++ BasisJ0N19D25B32.xs ++ BasisJ0N19D25B64.xs ++ BasisJ0N19D25B96.xs ++ BasisJ0N19D25B128.xs ++ BasisJ0N19D25B160.xs ++ BasisJ0N19D25B192.xs ++ BasisJ0N19D25B224.xs ++ BasisJ0N19D25B256.xs ++ BasisJ0N19D25B288.xs ++ BasisJ0N19D25B320.xs ++ BasisJ0N19D25B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0N19D25B0.proved BasisJ0N19D25B32.proved) BasisJ0N19D25B64.proved) BasisJ0N19D25B96.proved) BasisJ0N19D25B128.proved) BasisJ0N19D25B160.proved) BasisJ0N19D25B192.proved) BasisJ0N19D25B224.proved) BasisJ0N19D25B256.proved) BasisJ0N19D25B288.proved) BasisJ0N19D25B320.proved) BasisJ0N19D25B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry29

namespace Joint104.Literal.AngularCompletion.Entry29
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(80503995445505106, 0)]
def process := scan 0 227 57 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry29

namespace Joint104.Literal.AngularCompletion.Entry29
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
end Joint104.Literal.AngularCompletion.Entry29
namespace Joint104.Literal.AngularCompletion.Entry29
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 29 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry29

namespace Joint104.Literal.AngularCompletion.Entry30
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[30]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[30]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry30
namespace Joint104.Literal.AngularCompletion.Entry30
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0P7D10B0.xs ++ BasisJ0P7D10B32.xs ++ BasisJ0P7D10B64.xs ++ BasisJ0P7D10B96.xs ++ BasisJ0P7D10B128.xs ++ BasisJ0P7D10B160.xs ++ BasisJ0P7D10B192.xs ++ BasisJ0P7D10B224.xs ++ BasisJ0P7D10B256.xs ++ BasisJ0P7D10B288.xs ++ BasisJ0P7D10B320.xs ++ BasisJ0P7D10B352.xs ++ BasisJ0P7D10B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0P7D10B0.proved BasisJ0P7D10B32.proved) BasisJ0P7D10B64.proved) BasisJ0P7D10B96.proved) BasisJ0P7D10B128.proved) BasisJ0P7D10B160.proved) BasisJ0P7D10B192.proved) BasisJ0P7D10B224.proved) BasisJ0P7D10B256.proved) BasisJ0P7D10B288.proved) BasisJ0P7D10B320.proved) BasisJ0P7D10B352.proved) BasisJ0P7D10B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry30

namespace Joint104.Literal.AngularCompletion.Entry30
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(11457339764704326, 0)]
def process := scan 0 230 54 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 230 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 230 := both.1
theorem last : terminal angle 230 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry30

namespace Joint104.Literal.AngularCompletion.Entry30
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
end Joint104.Literal.AngularCompletion.Entry30
namespace Joint104.Literal.AngularCompletion.Entry30
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 30 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry30

namespace Joint104.Literal.AngularCompletion.Entry31
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[31]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[31]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry31
namespace Joint104.Literal.AngularCompletion.Entry31
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0N19D25B0.xs ++ BasisJ0N19D25B32.xs ++ BasisJ0N19D25B64.xs ++ BasisJ0N19D25B96.xs ++ BasisJ0N19D25B128.xs ++ BasisJ0N19D25B160.xs ++ BasisJ0N19D25B192.xs ++ BasisJ0N19D25B224.xs ++ BasisJ0N19D25B256.xs ++ BasisJ0N19D25B288.xs ++ BasisJ0N19D25B320.xs ++ BasisJ0N19D25B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0N19D25B0.proved BasisJ0N19D25B32.proved) BasisJ0N19D25B64.proved) BasisJ0N19D25B96.proved) BasisJ0N19D25B128.proved) BasisJ0N19D25B160.proved) BasisJ0N19D25B192.proved) BasisJ0N19D25B224.proved) BasisJ0N19D25B256.proved) BasisJ0N19D25B288.proved) BasisJ0N19D25B320.proved) BasisJ0N19D25B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry31

namespace Joint104.Literal.AngularCompletion.Entry31
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(96137525774022210, 0)]
def process := scan 0 227 57 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry31

namespace Joint104.Literal.AngularCompletion.Entry31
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
end Joint104.Literal.AngularCompletion.Entry31
namespace Joint104.Literal.AngularCompletion.Entry31
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 31 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry31

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run28 : Run Joint104.Angular.Entries00 Angular.bounds00 28 4 :=
  (chain (chain (one Entry28.correct) (one Entry29.correct)) (chain (one Entry30.correct) (one Entry31.correct)))
#print axioms run28
end Joint104.Literal.AngularCompletion
