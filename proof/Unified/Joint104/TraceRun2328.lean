import Unified.Joint104.Knots500
import Unified.Joint104.Ranges18
import Unified.Joint104.ScanBasisJ500N11D20At0
import Unified.Joint104.ScanBasisJ500N11D20At1
import Unified.Joint104.ScanBasisJ500N19D20At0
import Unified.Joint104.ScanBasisJ500N19D20At1
import Unified.Joint104.ScanBasisJ500P5D2At0
import Unified.Joint104.ScanBasisJ500P5D2At1
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry2328
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries18[24]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds18[24]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2328
namespace Joint104.Literal.AngularCompletion.Entry2328
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ500N19D20B0.xs ++ BasisJ500N19D20B32.xs ++ BasisJ500N19D20B64.xs ++ BasisJ500N19D20B96.xs ++ BasisJ500N19D20B128.xs ++ BasisJ500N19D20B160.xs ++ BasisJ500N19D20B192.xs ++ BasisJ500N19D20B224.xs ++ BasisJ500N19D20B256.xs ++ BasisJ500N19D20B288.xs ++ BasisJ500N19D20B320.xs ++ BasisJ500N19D20B352.xs ++ BasisJ500N19D20B384.xs ++ BasisJ500N19D20B416.xs ++ BasisJ500N19D20B448.xs ++ BasisJ500N19D20B480.xs ++ BasisJ500N19D20B512.xs ++ BasisJ500N19D20B544.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ500N19D20B0.proved BasisJ500N19D20B32.proved) BasisJ500N19D20B64.proved) BasisJ500N19D20B96.proved) BasisJ500N19D20B128.proved) BasisJ500N19D20B160.proved) BasisJ500N19D20B192.proved) BasisJ500N19D20B224.proved) BasisJ500N19D20B256.proved) BasisJ500N19D20B288.proved) BasisJ500N19D20B320.proved) BasisJ500N19D20B352.proved) BasisJ500N19D20B384.proved) BasisJ500N19D20B416.proved) BasisJ500N19D20B448.proved) BasisJ500N19D20B480.proved) BasisJ500N19D20B512.proved) BasisJ500N19D20B544.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2328

namespace Joint104.Literal.AngularCompletion.Entry2328
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(106194102222749659, 4261400393306470)]
def process := scan 0 226 57 points grid500.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2328

namespace Joint104.Literal.AngularCompletion.Entry2328
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid500.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots500,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid500.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry2328
namespace Joint104.Literal.AngularCompletion.Entry2328
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries18 bounds18 24 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2328

namespace Joint104.Literal.AngularCompletion.Entry2329
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries18[25]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds18[25]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2329
namespace Joint104.Literal.AngularCompletion.Entry2329
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ500N11D20B0.xs ++ BasisJ500N11D20B32.xs ++ BasisJ500N11D20B64.xs ++ BasisJ500N11D20B96.xs ++ BasisJ500N11D20B128.xs ++ BasisJ500N11D20B160.xs ++ BasisJ500N11D20B192.xs ++ BasisJ500N11D20B224.xs ++ BasisJ500N11D20B256.xs ++ BasisJ500N11D20B288.xs ++ BasisJ500N11D20B320.xs ++ BasisJ500N11D20B352.xs ++ BasisJ500N11D20B384.xs ++ BasisJ500N11D20B416.xs ++ BasisJ500N11D20B448.xs ++ BasisJ500N11D20B480.xs ++ BasisJ500N11D20B512.xs ++ BasisJ500N11D20B544.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ500N11D20B0.proved BasisJ500N11D20B32.proved) BasisJ500N11D20B64.proved) BasisJ500N11D20B96.proved) BasisJ500N11D20B128.proved) BasisJ500N11D20B160.proved) BasisJ500N11D20B192.proved) BasisJ500N11D20B224.proved) BasisJ500N11D20B256.proved) BasisJ500N11D20B288.proved) BasisJ500N11D20B320.proved) BasisJ500N11D20B352.proved) BasisJ500N11D20B384.proved) BasisJ500N11D20B416.proved) BasisJ500N11D20B448.proved) BasisJ500N11D20B480.proved) BasisJ500N11D20B512.proved) BasisJ500N11D20B544.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2329

namespace Joint104.Literal.AngularCompletion.Entry2329
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(90259416588179489, 3080499550642345)]
def process := scan 0 226 57 points grid500.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2329

namespace Joint104.Literal.AngularCompletion.Entry2329
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid500.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots500,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid500.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry2329
namespace Joint104.Literal.AngularCompletion.Entry2329
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries18 bounds18 25 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2329

namespace Joint104.Literal.AngularCompletion.Entry2330
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries18[26]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds18[26]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2330
namespace Joint104.Literal.AngularCompletion.Entry2330
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ500N11D20B0.xs ++ BasisJ500N11D20B32.xs ++ BasisJ500N11D20B64.xs ++ BasisJ500N11D20B96.xs ++ BasisJ500N11D20B128.xs ++ BasisJ500N11D20B160.xs ++ BasisJ500N11D20B192.xs ++ BasisJ500N11D20B224.xs ++ BasisJ500N11D20B256.xs ++ BasisJ500N11D20B288.xs ++ BasisJ500N11D20B320.xs ++ BasisJ500N11D20B352.xs ++ BasisJ500N11D20B384.xs ++ BasisJ500N11D20B416.xs ++ BasisJ500N11D20B448.xs ++ BasisJ500N11D20B480.xs ++ BasisJ500N11D20B512.xs ++ BasisJ500N11D20B544.xs ++ BasisJ500N11D20B576.xs ++ BasisJ500N11D20B608.xs ++ BasisJ500N11D20B640.xs ++ BasisJ500N11D20B672.xs ++ BasisJ500N11D20B704.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ500N11D20B0.proved BasisJ500N11D20B32.proved) BasisJ500N11D20B64.proved) BasisJ500N11D20B96.proved) BasisJ500N11D20B128.proved) BasisJ500N11D20B160.proved) BasisJ500N11D20B192.proved) BasisJ500N11D20B224.proved) BasisJ500N11D20B256.proved) BasisJ500N11D20B288.proved) BasisJ500N11D20B320.proved) BasisJ500N11D20B352.proved) BasisJ500N11D20B384.proved) BasisJ500N11D20B416.proved) BasisJ500N11D20B448.proved) BasisJ500N11D20B480.proved) BasisJ500N11D20B512.proved) BasisJ500N11D20B544.proved) BasisJ500N11D20B576.proved) BasisJ500N11D20B608.proved) BasisJ500N11D20B640.proved) BasisJ500N11D20B672.proved) BasisJ500N11D20B704.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2330

namespace Joint104.Literal.AngularCompletion.Entry2330
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(3259444098955207, 6514996930760755)]
def process := scan 0 231 52 points grid500.pick
def shifts := List.range 1
theorem both : degree 0 points = 231 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 231 := both.1
theorem last : terminal angle 231 52 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2330

namespace Joint104.Literal.AngularCompletion.Entry2330
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid500.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots500,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid500.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry2330
namespace Joint104.Literal.AngularCompletion.Entry2330
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries18 bounds18 26 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2330

namespace Joint104.Literal.AngularCompletion.Entry2331
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries18[27]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds18[27]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2331
namespace Joint104.Literal.AngularCompletion.Entry2331
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ500P5D2B0.xs ++ BasisJ500P5D2B32.xs ++ BasisJ500P5D2B64.xs ++ BasisJ500P5D2B96.xs ++ BasisJ500P5D2B128.xs ++ BasisJ500P5D2B160.xs ++ BasisJ500P5D2B192.xs ++ BasisJ500P5D2B224.xs ++ BasisJ500P5D2B256.xs ++ BasisJ500P5D2B288.xs ++ BasisJ500P5D2B320.xs ++ BasisJ500P5D2B352.xs ++ BasisJ500P5D2B384.xs ++ BasisJ500P5D2B416.xs ++ BasisJ500P5D2B448.xs ++ BasisJ500P5D2B480.xs ++ BasisJ500P5D2B512.xs ++ BasisJ500P5D2B544.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ500P5D2B0.proved BasisJ500P5D2B32.proved) BasisJ500P5D2B64.proved) BasisJ500P5D2B96.proved) BasisJ500P5D2B128.proved) BasisJ500P5D2B160.proved) BasisJ500P5D2B192.proved) BasisJ500P5D2B224.proved) BasisJ500P5D2B256.proved) BasisJ500P5D2B288.proved) BasisJ500P5D2B320.proved) BasisJ500P5D2B352.proved) BasisJ500P5D2B384.proved) BasisJ500P5D2B416.proved) BasisJ500P5D2B448.proved) BasisJ500P5D2B480.proved) BasisJ500P5D2B512.proved) BasisJ500P5D2B544.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2331

namespace Joint104.Literal.AngularCompletion.Entry2331
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(89860849701569417, 2642896763283352)]
def process := scan 0 226 57 points grid500.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2331

namespace Joint104.Literal.AngularCompletion.Entry2331
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid500.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots500,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid500.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry2331
namespace Joint104.Literal.AngularCompletion.Entry2331
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries18 bounds18 27 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2331

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run2328 : Run Joint104.Angular.Entries18 Angular.bounds18 24 4 :=
  (chain (chain (one Entry2328.correct) (one Entry2329.correct)) (chain (one Entry2330.correct) (one Entry2331.correct)))
#print axioms run2328
end Joint104.Literal.AngularCompletion
