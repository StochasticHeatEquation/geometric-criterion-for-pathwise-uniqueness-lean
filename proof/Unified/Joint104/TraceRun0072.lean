import Unified.Joint104.Knots110
import Unified.Joint104.Ranges00
import Unified.Joint104.ScanBasisJ110N11D20At0
import Unified.Joint104.ScanBasisJ110N19D20At0
import Unified.Joint104.ScanBasisJ110N19D20At1
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry72
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[72]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[72]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry72
namespace Joint104.Literal.AngularCompletion.Entry72
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110N19D20B0.xs ++ BasisJ110N19D20B32.xs ++ BasisJ110N19D20B64.xs ++ BasisJ110N19D20B96.xs ++ BasisJ110N19D20B128.xs ++ BasisJ110N19D20B160.xs ++ BasisJ110N19D20B192.xs ++ BasisJ110N19D20B224.xs ++ BasisJ110N19D20B256.xs ++ BasisJ110N19D20B288.xs ++ BasisJ110N19D20B320.xs ++ BasisJ110N19D20B352.xs ++ BasisJ110N19D20B384.xs ++ BasisJ110N19D20B416.xs ++ BasisJ110N19D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110N19D20B0.proved BasisJ110N19D20B32.proved) BasisJ110N19D20B64.proved) BasisJ110N19D20B96.proved) BasisJ110N19D20B128.proved) BasisJ110N19D20B160.proved) BasisJ110N19D20B192.proved) BasisJ110N19D20B224.proved) BasisJ110N19D20B256.proved) BasisJ110N19D20B288.proved) BasisJ110N19D20B320.proved) BasisJ110N19D20B352.proved) BasisJ110N19D20B384.proved) BasisJ110N19D20B416.proved) BasisJ110N19D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry72

namespace Joint104.Literal.AngularCompletion.Entry72
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(133888611137566525, 533772828283324)]
def process := scan 0 228 57 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry72

namespace Joint104.Literal.AngularCompletion.Entry72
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
end Joint104.Literal.AngularCompletion.Entry72
namespace Joint104.Literal.AngularCompletion.Entry72
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 72 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry72

namespace Joint104.Literal.AngularCompletion.Entry73
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[73]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[73]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry73
namespace Joint104.Literal.AngularCompletion.Entry73
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110N19D20B0.xs ++ BasisJ110N19D20B32.xs ++ BasisJ110N19D20B64.xs ++ BasisJ110N19D20B96.xs ++ BasisJ110N19D20B128.xs ++ BasisJ110N19D20B160.xs ++ BasisJ110N19D20B192.xs ++ BasisJ110N19D20B224.xs ++ BasisJ110N19D20B256.xs ++ BasisJ110N19D20B288.xs ++ BasisJ110N19D20B320.xs ++ BasisJ110N19D20B352.xs ++ BasisJ110N19D20B384.xs ++ BasisJ110N19D20B416.xs ++ BasisJ110N19D20B448.xs ++ BasisJ110N19D20B480.xs ++ BasisJ110N19D20B512.xs ++ BasisJ110N19D20B544.xs ++ BasisJ110N19D20B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110N19D20B0.proved BasisJ110N19D20B32.proved) BasisJ110N19D20B64.proved) BasisJ110N19D20B96.proved) BasisJ110N19D20B128.proved) BasisJ110N19D20B160.proved) BasisJ110N19D20B192.proved) BasisJ110N19D20B224.proved) BasisJ110N19D20B256.proved) BasisJ110N19D20B288.proved) BasisJ110N19D20B320.proved) BasisJ110N19D20B352.proved) BasisJ110N19D20B384.proved) BasisJ110N19D20B416.proved) BasisJ110N19D20B448.proved) BasisJ110N19D20B480.proved) BasisJ110N19D20B512.proved) BasisJ110N19D20B544.proved) BasisJ110N19D20B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry73

namespace Joint104.Literal.AngularCompletion.Entry73
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(889106414953682, 83953807012187)]
def process := scan 0 236 50 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 236 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 236 := both.1
theorem last : terminal angle 236 50 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry73

namespace Joint104.Literal.AngularCompletion.Entry73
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
end Joint104.Literal.AngularCompletion.Entry73
namespace Joint104.Literal.AngularCompletion.Entry73
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 73 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry73

namespace Joint104.Literal.AngularCompletion.Entry74
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[74]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[74]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry74
namespace Joint104.Literal.AngularCompletion.Entry74
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110N19D20B0.xs ++ BasisJ110N19D20B32.xs ++ BasisJ110N19D20B64.xs ++ BasisJ110N19D20B96.xs ++ BasisJ110N19D20B128.xs ++ BasisJ110N19D20B160.xs ++ BasisJ110N19D20B192.xs ++ BasisJ110N19D20B224.xs ++ BasisJ110N19D20B256.xs ++ BasisJ110N19D20B288.xs ++ BasisJ110N19D20B320.xs ++ BasisJ110N19D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110N19D20B0.proved BasisJ110N19D20B32.proved) BasisJ110N19D20B64.proved) BasisJ110N19D20B96.proved) BasisJ110N19D20B128.proved) BasisJ110N19D20B160.proved) BasisJ110N19D20B192.proved) BasisJ110N19D20B224.proved) BasisJ110N19D20B256.proved) BasisJ110N19D20B288.proved) BasisJ110N19D20B320.proved) BasisJ110N19D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry74

namespace Joint104.Literal.AngularCompletion.Entry74
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(107110145439284284, 48518705113610)]
def process := scan 0 227 57 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry74

namespace Joint104.Literal.AngularCompletion.Entry74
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
end Joint104.Literal.AngularCompletion.Entry74
namespace Joint104.Literal.AngularCompletion.Entry74
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 74 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry74

namespace Joint104.Literal.AngularCompletion.Entry75
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[75]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[75]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry75
namespace Joint104.Literal.AngularCompletion.Entry75
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110N11D20B0.xs ++ BasisJ110N11D20B32.xs ++ BasisJ110N11D20B64.xs ++ BasisJ110N11D20B96.xs ++ BasisJ110N11D20B128.xs ++ BasisJ110N11D20B160.xs ++ BasisJ110N11D20B192.xs ++ BasisJ110N11D20B224.xs ++ BasisJ110N11D20B256.xs ++ BasisJ110N11D20B288.xs ++ BasisJ110N11D20B320.xs ++ BasisJ110N11D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110N11D20B0.proved BasisJ110N11D20B32.proved) BasisJ110N11D20B64.proved) BasisJ110N11D20B96.proved) BasisJ110N11D20B128.proved) BasisJ110N11D20B160.proved) BasisJ110N11D20B192.proved) BasisJ110N11D20B224.proved) BasisJ110N11D20B256.proved) BasisJ110N11D20B288.proved) BasisJ110N11D20B320.proved) BasisJ110N11D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry75

namespace Joint104.Literal.AngularCompletion.Entry75
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(127960685717418549, 1208540166687892)]
def process := scan 0 226 57 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry75

namespace Joint104.Literal.AngularCompletion.Entry75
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
end Joint104.Literal.AngularCompletion.Entry75
namespace Joint104.Literal.AngularCompletion.Entry75
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 75 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry75

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run72 : Run Joint104.Angular.Entries00 Angular.bounds00 72 4 :=
  (chain (chain (one Entry72.correct) (one Entry73.correct)) (chain (one Entry74.correct) (one Entry75.correct)))
#print axioms run72
end Joint104.Literal.AngularCompletion
