import Unified.Joint104.Knots315
import Unified.Joint104.Ranges07
import Unified.Joint104.ScanBasisJ315N11D20At0
import Unified.Joint104.ScanBasisJ315N11D20At1
import Unified.Joint104.ScanBasisJ315P13D20At0
import Unified.Joint104.ScanBasisJ315P13D20At1
import Unified.Joint104.ScanBasisJ315P5D2At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry896
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries07[0]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds07[0]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry896
namespace Joint104.Literal.AngularCompletion.Entry896
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315N11D20B0.xs ++ BasisJ315N11D20B32.xs ++ BasisJ315N11D20B64.xs ++ BasisJ315N11D20B96.xs ++ BasisJ315N11D20B128.xs ++ BasisJ315N11D20B160.xs ++ BasisJ315N11D20B192.xs ++ BasisJ315N11D20B224.xs ++ BasisJ315N11D20B256.xs ++ BasisJ315N11D20B288.xs ++ BasisJ315N11D20B320.xs ++ BasisJ315N11D20B352.xs ++ BasisJ315N11D20B384.xs ++ BasisJ315N11D20B416.xs ++ BasisJ315N11D20B448.xs ++ BasisJ315N11D20B480.xs ++ BasisJ315N11D20B512.xs ++ BasisJ315N11D20B544.xs ++ BasisJ315N11D20B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315N11D20B0.proved BasisJ315N11D20B32.proved) BasisJ315N11D20B64.proved) BasisJ315N11D20B96.proved) BasisJ315N11D20B128.proved) BasisJ315N11D20B160.proved) BasisJ315N11D20B192.proved) BasisJ315N11D20B224.proved) BasisJ315N11D20B256.proved) BasisJ315N11D20B288.proved) BasisJ315N11D20B320.proved) BasisJ315N11D20B352.proved) BasisJ315N11D20B384.proved) BasisJ315N11D20B416.proved) BasisJ315N11D20B448.proved) BasisJ315N11D20B480.proved) BasisJ315N11D20B512.proved) BasisJ315N11D20B544.proved) BasisJ315N11D20B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry896

namespace Joint104.Literal.AngularCompletion.Entry896
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(1756460780611683, 5682620625746822)]
def process := scan 0 232 51 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 232 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 232 := both.1
theorem last : terminal angle 232 51 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry896

namespace Joint104.Literal.AngularCompletion.Entry896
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
end Joint104.Literal.AngularCompletion.Entry896
namespace Joint104.Literal.AngularCompletion.Entry896
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries07 bounds07 0 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry896

namespace Joint104.Literal.AngularCompletion.Entry897
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries07[1]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds07[1]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry897
namespace Joint104.Literal.AngularCompletion.Entry897
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315P13D20B0.xs ++ BasisJ315P13D20B32.xs ++ BasisJ315P13D20B64.xs ++ BasisJ315P13D20B96.xs ++ BasisJ315P13D20B128.xs ++ BasisJ315P13D20B160.xs ++ BasisJ315P13D20B192.xs ++ BasisJ315P13D20B224.xs ++ BasisJ315P13D20B256.xs ++ BasisJ315P13D20B288.xs ++ BasisJ315P13D20B320.xs ++ BasisJ315P13D20B352.xs ++ BasisJ315P13D20B384.xs ++ BasisJ315P13D20B416.xs ++ BasisJ315P13D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315P13D20B0.proved BasisJ315P13D20B32.proved) BasisJ315P13D20B64.proved) BasisJ315P13D20B96.proved) BasisJ315P13D20B128.proved) BasisJ315P13D20B160.proved) BasisJ315P13D20B192.proved) BasisJ315P13D20B224.proved) BasisJ315P13D20B256.proved) BasisJ315P13D20B288.proved) BasisJ315P13D20B320.proved) BasisJ315P13D20B352.proved) BasisJ315P13D20B384.proved) BasisJ315P13D20B416.proved) BasisJ315P13D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry897

namespace Joint104.Literal.AngularCompletion.Entry897
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(104134176345310788, 1790957209105659)]
def process := scan 0 226 57 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry897

namespace Joint104.Literal.AngularCompletion.Entry897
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
end Joint104.Literal.AngularCompletion.Entry897
namespace Joint104.Literal.AngularCompletion.Entry897
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries07 bounds07 1 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry897

namespace Joint104.Literal.AngularCompletion.Entry898
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries07[2]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds07[2]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry898
namespace Joint104.Literal.AngularCompletion.Entry898
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315P13D20B0.xs ++ BasisJ315P13D20B32.xs ++ BasisJ315P13D20B64.xs ++ BasisJ315P13D20B96.xs ++ BasisJ315P13D20B128.xs ++ BasisJ315P13D20B160.xs ++ BasisJ315P13D20B192.xs ++ BasisJ315P13D20B224.xs ++ BasisJ315P13D20B256.xs ++ BasisJ315P13D20B288.xs ++ BasisJ315P13D20B320.xs ++ BasisJ315P13D20B352.xs ++ BasisJ315P13D20B384.xs ++ BasisJ315P13D20B416.xs ++ BasisJ315P13D20B448.xs ++ BasisJ315P13D20B480.xs ++ BasisJ315P13D20B512.xs ++ BasisJ315P13D20B544.xs ++ BasisJ315P13D20B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315P13D20B0.proved BasisJ315P13D20B32.proved) BasisJ315P13D20B64.proved) BasisJ315P13D20B96.proved) BasisJ315P13D20B128.proved) BasisJ315P13D20B160.proved) BasisJ315P13D20B192.proved) BasisJ315P13D20B224.proved) BasisJ315P13D20B256.proved) BasisJ315P13D20B288.proved) BasisJ315P13D20B320.proved) BasisJ315P13D20B352.proved) BasisJ315P13D20B384.proved) BasisJ315P13D20B416.proved) BasisJ315P13D20B448.proved) BasisJ315P13D20B480.proved) BasisJ315P13D20B512.proved) BasisJ315P13D20B544.proved) BasisJ315P13D20B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry898

namespace Joint104.Literal.AngularCompletion.Entry898
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(1715687766193712, 2749062905235438)]
def process := scan 0 232 51 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 232 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 232 := both.1
theorem last : terminal angle 232 51 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry898

namespace Joint104.Literal.AngularCompletion.Entry898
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
end Joint104.Literal.AngularCompletion.Entry898
namespace Joint104.Literal.AngularCompletion.Entry898
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries07 bounds07 2 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry898

namespace Joint104.Literal.AngularCompletion.Entry899
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries07[3]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds07[3]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry899
namespace Joint104.Literal.AngularCompletion.Entry899
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315P5D2B0.xs ++ BasisJ315P5D2B32.xs ++ BasisJ315P5D2B64.xs ++ BasisJ315P5D2B96.xs ++ BasisJ315P5D2B128.xs ++ BasisJ315P5D2B160.xs ++ BasisJ315P5D2B192.xs ++ BasisJ315P5D2B224.xs ++ BasisJ315P5D2B256.xs ++ BasisJ315P5D2B288.xs ++ BasisJ315P5D2B320.xs ++ BasisJ315P5D2B352.xs ++ BasisJ315P5D2B384.xs ++ BasisJ315P5D2B416.xs ++ BasisJ315P5D2B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315P5D2B0.proved BasisJ315P5D2B32.proved) BasisJ315P5D2B64.proved) BasisJ315P5D2B96.proved) BasisJ315P5D2B128.proved) BasisJ315P5D2B160.proved) BasisJ315P5D2B192.proved) BasisJ315P5D2B224.proved) BasisJ315P5D2B256.proved) BasisJ315P5D2B288.proved) BasisJ315P5D2B320.proved) BasisJ315P5D2B352.proved) BasisJ315P5D2B384.proved) BasisJ315P5D2B416.proved) BasisJ315P5D2B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry899

namespace Joint104.Literal.AngularCompletion.Entry899
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(102487428278899658, 1553083746714454)]
def process := scan 0 226 57 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry899

namespace Joint104.Literal.AngularCompletion.Entry899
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
end Joint104.Literal.AngularCompletion.Entry899
namespace Joint104.Literal.AngularCompletion.Entry899
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries07 bounds07 3 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry899

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run896 : Run Joint104.Angular.Entries07 Angular.bounds07 0 4 :=
  (chain (chain (one Entry896.correct) (one Entry897.correct)) (chain (one Entry898.correct) (one Entry899.correct)))
#print axioms run896
end Joint104.Literal.AngularCompletion
