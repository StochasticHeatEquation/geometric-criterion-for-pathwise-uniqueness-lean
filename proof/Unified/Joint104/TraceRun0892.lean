import Unified.Joint104.Knots315
import Unified.Joint104.Ranges06
import Unified.Joint104.ScanBasisJ315N11D20At0
import Unified.Joint104.ScanBasisJ315N19D20At0
import Unified.Joint104.ScanBasisJ315N19D20At1
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry892
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries06[124]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds06[124]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry892
namespace Joint104.Literal.AngularCompletion.Entry892
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315N19D20B0.xs ++ BasisJ315N19D20B32.xs ++ BasisJ315N19D20B64.xs ++ BasisJ315N19D20B96.xs ++ BasisJ315N19D20B128.xs ++ BasisJ315N19D20B160.xs ++ BasisJ315N19D20B192.xs ++ BasisJ315N19D20B224.xs ++ BasisJ315N19D20B256.xs ++ BasisJ315N19D20B288.xs ++ BasisJ315N19D20B320.xs ++ BasisJ315N19D20B352.xs ++ BasisJ315N19D20B384.xs ++ BasisJ315N19D20B416.xs ++ BasisJ315N19D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315N19D20B0.proved BasisJ315N19D20B32.proved) BasisJ315N19D20B64.proved) BasisJ315N19D20B96.proved) BasisJ315N19D20B128.proved) BasisJ315N19D20B160.proved) BasisJ315N19D20B192.proved) BasisJ315N19D20B224.proved) BasisJ315N19D20B256.proved) BasisJ315N19D20B288.proved) BasisJ315N19D20B320.proved) BasisJ315N19D20B352.proved) BasisJ315N19D20B384.proved) BasisJ315N19D20B416.proved) BasisJ315N19D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry892

namespace Joint104.Literal.AngularCompletion.Entry892
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(140646612384775203, 3901503023265706)]
def process := scan 0 226 57 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry892

namespace Joint104.Literal.AngularCompletion.Entry892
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
end Joint104.Literal.AngularCompletion.Entry892
namespace Joint104.Literal.AngularCompletion.Entry892
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries06 bounds06 124 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry892

namespace Joint104.Literal.AngularCompletion.Entry893
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries06[125]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds06[125]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry893
namespace Joint104.Literal.AngularCompletion.Entry893
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315N19D20B0.xs ++ BasisJ315N19D20B32.xs ++ BasisJ315N19D20B64.xs ++ BasisJ315N19D20B96.xs ++ BasisJ315N19D20B128.xs ++ BasisJ315N19D20B160.xs ++ BasisJ315N19D20B192.xs ++ BasisJ315N19D20B224.xs ++ BasisJ315N19D20B256.xs ++ BasisJ315N19D20B288.xs ++ BasisJ315N19D20B320.xs ++ BasisJ315N19D20B352.xs ++ BasisJ315N19D20B384.xs ++ BasisJ315N19D20B416.xs ++ BasisJ315N19D20B448.xs ++ BasisJ315N19D20B480.xs ++ BasisJ315N19D20B512.xs ++ BasisJ315N19D20B544.xs ++ BasisJ315N19D20B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315N19D20B0.proved BasisJ315N19D20B32.proved) BasisJ315N19D20B64.proved) BasisJ315N19D20B96.proved) BasisJ315N19D20B128.proved) BasisJ315N19D20B160.proved) BasisJ315N19D20B192.proved) BasisJ315N19D20B224.proved) BasisJ315N19D20B256.proved) BasisJ315N19D20B288.proved) BasisJ315N19D20B320.proved) BasisJ315N19D20B352.proved) BasisJ315N19D20B384.proved) BasisJ315N19D20B416.proved) BasisJ315N19D20B448.proved) BasisJ315N19D20B480.proved) BasisJ315N19D20B512.proved) BasisJ315N19D20B544.proved) BasisJ315N19D20B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry893

namespace Joint104.Literal.AngularCompletion.Entry893
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(9339918866462487, 108964840607813)]
def process := scan 0 232 54 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 232 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 232 := both.1
theorem last : terminal angle 232 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry893

namespace Joint104.Literal.AngularCompletion.Entry893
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
end Joint104.Literal.AngularCompletion.Entry893
namespace Joint104.Literal.AngularCompletion.Entry893
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries06 bounds06 125 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry893

namespace Joint104.Literal.AngularCompletion.Entry894
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries06[126]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds06[126]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry894
namespace Joint104.Literal.AngularCompletion.Entry894
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315N11D20B0.xs ++ BasisJ315N11D20B32.xs ++ BasisJ315N11D20B64.xs ++ BasisJ315N11D20B96.xs ++ BasisJ315N11D20B128.xs ++ BasisJ315N11D20B160.xs ++ BasisJ315N11D20B192.xs ++ BasisJ315N11D20B224.xs ++ BasisJ315N11D20B256.xs ++ BasisJ315N11D20B288.xs ++ BasisJ315N11D20B320.xs ++ BasisJ315N11D20B352.xs ++ BasisJ315N11D20B384.xs ++ BasisJ315N11D20B416.xs ++ BasisJ315N11D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315N11D20B0.proved BasisJ315N11D20B32.proved) BasisJ315N11D20B64.proved) BasisJ315N11D20B96.proved) BasisJ315N11D20B128.proved) BasisJ315N11D20B160.proved) BasisJ315N11D20B192.proved) BasisJ315N11D20B224.proved) BasisJ315N11D20B256.proved) BasisJ315N11D20B288.proved) BasisJ315N11D20B320.proved) BasisJ315N11D20B352.proved) BasisJ315N11D20B384.proved) BasisJ315N11D20B416.proved) BasisJ315N11D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry894

namespace Joint104.Literal.AngularCompletion.Entry894
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(107951072566526767, 2839482770978635)]
def process := scan 0 226 57 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry894

namespace Joint104.Literal.AngularCompletion.Entry894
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
end Joint104.Literal.AngularCompletion.Entry894
namespace Joint104.Literal.AngularCompletion.Entry894
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries06 bounds06 126 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry894

namespace Joint104.Literal.AngularCompletion.Entry895
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries06[127]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds06[127]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry895
namespace Joint104.Literal.AngularCompletion.Entry895
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315N11D20B0.xs ++ BasisJ315N11D20B32.xs ++ BasisJ315N11D20B64.xs ++ BasisJ315N11D20B96.xs ++ BasisJ315N11D20B128.xs ++ BasisJ315N11D20B160.xs ++ BasisJ315N11D20B192.xs ++ BasisJ315N11D20B224.xs ++ BasisJ315N11D20B256.xs ++ BasisJ315N11D20B288.xs ++ BasisJ315N11D20B320.xs ++ BasisJ315N11D20B352.xs ++ BasisJ315N11D20B384.xs ++ BasisJ315N11D20B416.xs ++ BasisJ315N11D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315N11D20B0.proved BasisJ315N11D20B32.proved) BasisJ315N11D20B64.proved) BasisJ315N11D20B96.proved) BasisJ315N11D20B128.proved) BasisJ315N11D20B160.proved) BasisJ315N11D20B192.proved) BasisJ315N11D20B224.proved) BasisJ315N11D20B256.proved) BasisJ315N11D20B288.proved) BasisJ315N11D20B320.proved) BasisJ315N11D20B352.proved) BasisJ315N11D20B384.proved) BasisJ315N11D20B416.proved) BasisJ315N11D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry895

namespace Joint104.Literal.AngularCompletion.Entry895
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(105284169679268558, 2047701224779915)]
def process := scan 0 226 57 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry895

namespace Joint104.Literal.AngularCompletion.Entry895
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
end Joint104.Literal.AngularCompletion.Entry895
namespace Joint104.Literal.AngularCompletion.Entry895
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries06 bounds06 127 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry895

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run892 : Run Joint104.Angular.Entries06 Angular.bounds06 124 4 :=
  (chain (chain (one Entry892.correct) (one Entry893.correct)) (chain (one Entry894.correct) (one Entry895.correct)))
#print axioms run892
end Joint104.Literal.AngularCompletion
