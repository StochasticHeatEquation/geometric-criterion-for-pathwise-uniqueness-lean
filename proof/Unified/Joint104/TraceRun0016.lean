import Unified.Joint104.Ranges00
import Unified.Joint104.ScanBasisJ0N11D20At0
import Unified.Joint104.ScanBasisJ0P13D20At0
import Unified.Joint104.ScanBasisJ0P5D2At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry16
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[16]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[16]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry16
namespace Joint104.Literal.AngularCompletion.Entry16
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0N11D20B0.xs ++ BasisJ0N11D20B32.xs ++ BasisJ0N11D20B64.xs ++ BasisJ0N11D20B96.xs ++ BasisJ0N11D20B128.xs ++ BasisJ0N11D20B160.xs ++ BasisJ0N11D20B192.xs ++ BasisJ0N11D20B224.xs ++ BasisJ0N11D20B256.xs ++ BasisJ0N11D20B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0N11D20B0.proved BasisJ0N11D20B32.proved) BasisJ0N11D20B64.proved) BasisJ0N11D20B96.proved) BasisJ0N11D20B128.proved) BasisJ0N11D20B160.proved) BasisJ0N11D20B192.proved) BasisJ0N11D20B224.proved) BasisJ0N11D20B256.proved) BasisJ0N11D20B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry16

namespace Joint104.Literal.AngularCompletion.Entry16
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(73899575810604653, 0)]
def process := scan 0 226 57 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry16

namespace Joint104.Literal.AngularCompletion.Entry16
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
end Joint104.Literal.AngularCompletion.Entry16
namespace Joint104.Literal.AngularCompletion.Entry16
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 16 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry16

namespace Joint104.Literal.AngularCompletion.Entry17
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[17]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[17]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry17
namespace Joint104.Literal.AngularCompletion.Entry17
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0N11D20B0.xs ++ BasisJ0N11D20B32.xs ++ BasisJ0N11D20B64.xs ++ BasisJ0N11D20B96.xs ++ BasisJ0N11D20B128.xs ++ BasisJ0N11D20B160.xs ++ BasisJ0N11D20B192.xs ++ BasisJ0N11D20B224.xs ++ BasisJ0N11D20B256.xs ++ BasisJ0N11D20B288.xs ++ BasisJ0N11D20B320.xs ++ BasisJ0N11D20B352.xs ++ BasisJ0N11D20B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0N11D20B0.proved BasisJ0N11D20B32.proved) BasisJ0N11D20B64.proved) BasisJ0N11D20B96.proved) BasisJ0N11D20B128.proved) BasisJ0N11D20B160.proved) BasisJ0N11D20B192.proved) BasisJ0N11D20B224.proved) BasisJ0N11D20B256.proved) BasisJ0N11D20B288.proved) BasisJ0N11D20B320.proved) BasisJ0N11D20B352.proved) BasisJ0N11D20B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry17

namespace Joint104.Literal.AngularCompletion.Entry17
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(4253426553803617, 0)]
def process := scan 0 231 52 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 231 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 231 := both.1
theorem last : terminal angle 231 52 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry17

namespace Joint104.Literal.AngularCompletion.Entry17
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
end Joint104.Literal.AngularCompletion.Entry17
namespace Joint104.Literal.AngularCompletion.Entry17
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 17 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry17

namespace Joint104.Literal.AngularCompletion.Entry18
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[18]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[18]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry18
namespace Joint104.Literal.AngularCompletion.Entry18
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0P13D20B0.xs ++ BasisJ0P13D20B32.xs ++ BasisJ0P13D20B64.xs ++ BasisJ0P13D20B96.xs ++ BasisJ0P13D20B128.xs ++ BasisJ0P13D20B160.xs ++ BasisJ0P13D20B192.xs ++ BasisJ0P13D20B224.xs ++ BasisJ0P13D20B256.xs ++ BasisJ0P13D20B288.xs ++ BasisJ0P13D20B320.xs ++ BasisJ0P13D20B352.xs ++ BasisJ0P13D20B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0P13D20B0.proved BasisJ0P13D20B32.proved) BasisJ0P13D20B64.proved) BasisJ0P13D20B96.proved) BasisJ0P13D20B128.proved) BasisJ0P13D20B160.proved) BasisJ0P13D20B192.proved) BasisJ0P13D20B224.proved) BasisJ0P13D20B256.proved) BasisJ0P13D20B288.proved) BasisJ0P13D20B320.proved) BasisJ0P13D20B352.proved) BasisJ0P13D20B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry18

namespace Joint104.Literal.AngularCompletion.Entry18
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(3324910383667667, 0)]
def process := scan 0 231 52 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 231 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 231 := both.1
theorem last : terminal angle 231 52 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry18

namespace Joint104.Literal.AngularCompletion.Entry18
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
end Joint104.Literal.AngularCompletion.Entry18
namespace Joint104.Literal.AngularCompletion.Entry18
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 18 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry18

namespace Joint104.Literal.AngularCompletion.Entry19
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[19]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[19]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry19
namespace Joint104.Literal.AngularCompletion.Entry19
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0P5D2B0.xs ++ BasisJ0P5D2B32.xs ++ BasisJ0P5D2B64.xs ++ BasisJ0P5D2B96.xs ++ BasisJ0P5D2B128.xs ++ BasisJ0P5D2B160.xs ++ BasisJ0P5D2B192.xs ++ BasisJ0P5D2B224.xs ++ BasisJ0P5D2B256.xs ++ BasisJ0P5D2B288.xs ++ BasisJ0P5D2B320.xs ++ BasisJ0P5D2B352.xs ++ BasisJ0P5D2B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0P5D2B0.proved BasisJ0P5D2B32.proved) BasisJ0P5D2B64.proved) BasisJ0P5D2B96.proved) BasisJ0P5D2B128.proved) BasisJ0P5D2B160.proved) BasisJ0P5D2B192.proved) BasisJ0P5D2B224.proved) BasisJ0P5D2B256.proved) BasisJ0P5D2B288.proved) BasisJ0P5D2B320.proved) BasisJ0P5D2B352.proved) BasisJ0P5D2B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry19

namespace Joint104.Literal.AngularCompletion.Entry19
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(2780313563860529, 0)]
def process := scan 0 231 52 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 231 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 231 := both.1
theorem last : terminal angle 231 52 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry19

namespace Joint104.Literal.AngularCompletion.Entry19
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
end Joint104.Literal.AngularCompletion.Entry19
namespace Joint104.Literal.AngularCompletion.Entry19
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 19 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry19

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run16 : Run Joint104.Angular.Entries00 Angular.bounds00 16 4 :=
  (chain (chain (one Entry16.correct) (one Entry17.correct)) (chain (one Entry18.correct) (one Entry19.correct)))
#print axioms run16
end Joint104.Literal.AngularCompletion
