import Unified.Joint104.Knots180
import Unified.Joint104.Ranges01
import Unified.Joint104.ScanBasisJ180P0D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry132
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[4]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[4]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry132
namespace Joint104.Literal.AngularCompletion.Entry132
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180P0D1B0.xs ++ BasisJ180P0D1B32.xs ++ BasisJ180P0D1B64.xs ++ BasisJ180P0D1B96.xs ++ BasisJ180P0D1B128.xs ++ BasisJ180P0D1B160.xs ++ BasisJ180P0D1B192.xs ++ BasisJ180P0D1B224.xs ++ BasisJ180P0D1B256.xs ++ BasisJ180P0D1B288.xs ++ BasisJ180P0D1B320.xs ++ BasisJ180P0D1B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180P0D1B0.proved BasisJ180P0D1B32.proved) BasisJ180P0D1B64.proved) BasisJ180P0D1B96.proved) BasisJ180P0D1B128.proved) BasisJ180P0D1B160.proved) BasisJ180P0D1B192.proved) BasisJ180P0D1B224.proved) BasisJ180P0D1B256.proved) BasisJ180P0D1B288.proved) BasisJ180P0D1B320.proved) BasisJ180P0D1B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry132

namespace Joint104.Literal.AngularCompletion.Entry132
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(14874234000718764, 4111315863900312)]
def process := scan 0 228 54 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry132

namespace Joint104.Literal.AngularCompletion.Entry132
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid180.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots180,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid180.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry132
namespace Joint104.Literal.AngularCompletion.Entry132
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 4 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry132

namespace Joint104.Literal.AngularCompletion.Entry133
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[5]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[5]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry133
namespace Joint104.Literal.AngularCompletion.Entry133
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180P0D1B0.xs ++ BasisJ180P0D1B32.xs ++ BasisJ180P0D1B64.xs ++ BasisJ180P0D1B96.xs ++ BasisJ180P0D1B128.xs ++ BasisJ180P0D1B160.xs ++ BasisJ180P0D1B192.xs ++ BasisJ180P0D1B224.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180P0D1B0.proved BasisJ180P0D1B32.proved) BasisJ180P0D1B64.proved) BasisJ180P0D1B96.proved) BasisJ180P0D1B128.proved) BasisJ180P0D1B160.proved) BasisJ180P0D1B192.proved) BasisJ180P0D1B224.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry133

namespace Joint104.Literal.AngularCompletion.Entry133
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(77769866268990738, 124503905815312)]
def process := scan 0 224 57 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 224 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 224 := both.1
theorem last : terminal angle 224 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry133

namespace Joint104.Literal.AngularCompletion.Entry133
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid180.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots180,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid180.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry133
namespace Joint104.Literal.AngularCompletion.Entry133
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 5 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry133

namespace Joint104.Literal.AngularCompletion.Entry134
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[6]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[6]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry134
namespace Joint104.Literal.AngularCompletion.Entry134
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180P0D1B0.xs ++ BasisJ180P0D1B32.xs ++ BasisJ180P0D1B64.xs ++ BasisJ180P0D1B96.xs ++ BasisJ180P0D1B128.xs ++ BasisJ180P0D1B160.xs ++ BasisJ180P0D1B192.xs ++ BasisJ180P0D1B224.xs ++ BasisJ180P0D1B256.xs ++ BasisJ180P0D1B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180P0D1B0.proved BasisJ180P0D1B32.proved) BasisJ180P0D1B64.proved) BasisJ180P0D1B96.proved) BasisJ180P0D1B128.proved) BasisJ180P0D1B160.proved) BasisJ180P0D1B192.proved) BasisJ180P0D1B224.proved) BasisJ180P0D1B256.proved) BasisJ180P0D1B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry134

namespace Joint104.Literal.AngularCompletion.Entry134
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(28823039982940641, 2692542230570712)]
def process := scan 0 227 55 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry134

namespace Joint104.Literal.AngularCompletion.Entry134
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid180.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots180,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid180.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry134
namespace Joint104.Literal.AngularCompletion.Entry134
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 6 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry134

namespace Joint104.Literal.AngularCompletion.Entry135
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[7]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[7]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry135
namespace Joint104.Literal.AngularCompletion.Entry135
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180P0D1B0.xs ++ BasisJ180P0D1B32.xs ++ BasisJ180P0D1B64.xs ++ BasisJ180P0D1B96.xs ++ BasisJ180P0D1B128.xs ++ BasisJ180P0D1B160.xs ++ BasisJ180P0D1B192.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180P0D1B0.proved BasisJ180P0D1B32.proved) BasisJ180P0D1B64.proved) BasisJ180P0D1B96.proved) BasisJ180P0D1B128.proved) BasisJ180P0D1B160.proved) BasisJ180P0D1B192.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry135

namespace Joint104.Literal.AngularCompletion.Entry135
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(123448391604566744, 3077812395668634)]
def process := scan 0 223 57 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 223 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 223 := both.1
theorem last : terminal angle 223 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry135

namespace Joint104.Literal.AngularCompletion.Entry135
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid180.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots180,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid180.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry135
namespace Joint104.Literal.AngularCompletion.Entry135
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 7 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry135

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run132 : Run Joint104.Angular.Entries01 Angular.bounds01 4 4 :=
  (chain (chain (one Entry132.correct) (one Entry133.correct)) (chain (one Entry134.correct) (one Entry135.correct)))
#print axioms run132
end Joint104.Literal.AngularCompletion
