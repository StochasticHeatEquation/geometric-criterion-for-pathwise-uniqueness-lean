import Unified.Joint104.Knots180
import Unified.Joint104.Ranges01
import Unified.Joint104.ScanBasisJ180P0D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry188
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[60]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[60]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry188
namespace Joint104.Literal.AngularCompletion.Entry188
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180P0D1B0.xs ++ BasisJ180P0D1B32.xs ++ BasisJ180P0D1B64.xs ++ BasisJ180P0D1B96.xs ++ BasisJ180P0D1B128.xs ++ BasisJ180P0D1B160.xs ++ BasisJ180P0D1B192.xs ++ BasisJ180P0D1B224.xs ++ BasisJ180P0D1B256.xs ++ BasisJ180P0D1B288.xs ++ BasisJ180P0D1B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180P0D1B0.proved BasisJ180P0D1B32.proved) BasisJ180P0D1B64.proved) BasisJ180P0D1B96.proved) BasisJ180P0D1B128.proved) BasisJ180P0D1B160.proved) BasisJ180P0D1B192.proved) BasisJ180P0D1B224.proved) BasisJ180P0D1B256.proved) BasisJ180P0D1B288.proved) BasisJ180P0D1B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry188

namespace Joint104.Literal.AngularCompletion.Entry188
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(107084786959587874, 1158754691872920)]
def process := scan 0 225 57 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry188

namespace Joint104.Literal.AngularCompletion.Entry188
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
end Joint104.Literal.AngularCompletion.Entry188
namespace Joint104.Literal.AngularCompletion.Entry188
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 60 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry188

namespace Joint104.Literal.AngularCompletion.Entry189
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[61]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[61]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry189
namespace Joint104.Literal.AngularCompletion.Entry189
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180P0D1B0.xs ++ BasisJ180P0D1B32.xs ++ BasisJ180P0D1B64.xs ++ BasisJ180P0D1B96.xs ++ BasisJ180P0D1B128.xs ++ BasisJ180P0D1B160.xs ++ BasisJ180P0D1B192.xs ++ BasisJ180P0D1B224.xs ++ BasisJ180P0D1B256.xs ++ BasisJ180P0D1B288.xs ++ BasisJ180P0D1B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180P0D1B0.proved BasisJ180P0D1B32.proved) BasisJ180P0D1B64.proved) BasisJ180P0D1B96.proved) BasisJ180P0D1B128.proved) BasisJ180P0D1B160.proved) BasisJ180P0D1B192.proved) BasisJ180P0D1B224.proved) BasisJ180P0D1B256.proved) BasisJ180P0D1B288.proved) BasisJ180P0D1B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry189

namespace Joint104.Literal.AngularCompletion.Entry189
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(119325430305631073, 2130834526261888)]
def process := scan 0 225 57 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry189

namespace Joint104.Literal.AngularCompletion.Entry189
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
end Joint104.Literal.AngularCompletion.Entry189
namespace Joint104.Literal.AngularCompletion.Entry189
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 61 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry189

namespace Joint104.Literal.AngularCompletion.Entry190
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[62]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[62]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry190
namespace Joint104.Literal.AngularCompletion.Entry190
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180P0D1B0.xs ++ BasisJ180P0D1B32.xs ++ BasisJ180P0D1B64.xs ++ BasisJ180P0D1B96.xs ++ BasisJ180P0D1B128.xs ++ BasisJ180P0D1B160.xs ++ BasisJ180P0D1B192.xs ++ BasisJ180P0D1B224.xs ++ BasisJ180P0D1B256.xs ++ BasisJ180P0D1B288.xs ++ BasisJ180P0D1B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180P0D1B0.proved BasisJ180P0D1B32.proved) BasisJ180P0D1B64.proved) BasisJ180P0D1B96.proved) BasisJ180P0D1B128.proved) BasisJ180P0D1B160.proved) BasisJ180P0D1B192.proved) BasisJ180P0D1B224.proved) BasisJ180P0D1B256.proved) BasisJ180P0D1B288.proved) BasisJ180P0D1B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry190

namespace Joint104.Literal.AngularCompletion.Entry190
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(134540389618432980, 4268771540520470)]
def process := scan 0 225 57 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry190

namespace Joint104.Literal.AngularCompletion.Entry190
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
end Joint104.Literal.AngularCompletion.Entry190
namespace Joint104.Literal.AngularCompletion.Entry190
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 62 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry190

namespace Joint104.Literal.AngularCompletion.Entry191
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[63]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[63]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry191
namespace Joint104.Literal.AngularCompletion.Entry191
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180P0D1B0.xs ++ BasisJ180P0D1B32.xs ++ BasisJ180P0D1B64.xs ++ BasisJ180P0D1B96.xs ++ BasisJ180P0D1B128.xs ++ BasisJ180P0D1B160.xs ++ BasisJ180P0D1B192.xs ++ BasisJ180P0D1B224.xs ++ BasisJ180P0D1B256.xs ++ BasisJ180P0D1B288.xs ++ BasisJ180P0D1B320.xs ++ BasisJ180P0D1B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180P0D1B0.proved BasisJ180P0D1B32.proved) BasisJ180P0D1B64.proved) BasisJ180P0D1B96.proved) BasisJ180P0D1B128.proved) BasisJ180P0D1B160.proved) BasisJ180P0D1B192.proved) BasisJ180P0D1B224.proved) BasisJ180P0D1B256.proved) BasisJ180P0D1B288.proved) BasisJ180P0D1B320.proved) BasisJ180P0D1B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry191

namespace Joint104.Literal.AngularCompletion.Entry191
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(76723027597153545, 98997594223501)]
def process := scan 0 226 57 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry191

namespace Joint104.Literal.AngularCompletion.Entry191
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
end Joint104.Literal.AngularCompletion.Entry191
namespace Joint104.Literal.AngularCompletion.Entry191
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 63 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry191

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run188 : Run Joint104.Angular.Entries01 Angular.bounds01 60 4 :=
  (chain (chain (one Entry188.correct) (one Entry189.correct)) (chain (one Entry190.correct) (one Entry191.correct)))
#print axioms run188
end Joint104.Literal.AngularCompletion
