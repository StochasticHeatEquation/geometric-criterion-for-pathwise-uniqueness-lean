import Unified.Joint104.Knots240
import Unified.Joint104.Ranges02
import Unified.Joint104.ScanBasisJ240N11D20At0
import Unified.Joint104.ScanBasisJ240P13D20At0
import Unified.Joint104.ScanBasisJ240P9D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry264
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries02[8]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds02[8]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry264
namespace Joint104.Literal.AngularCompletion.Entry264
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240N11D20B0.xs ++ BasisJ240N11D20B32.xs ++ BasisJ240N11D20B64.xs ++ BasisJ240N11D20B96.xs ++ BasisJ240N11D20B128.xs ++ BasisJ240N11D20B160.xs ++ BasisJ240N11D20B192.xs ++ BasisJ240N11D20B224.xs ++ BasisJ240N11D20B256.xs ++ BasisJ240N11D20B288.xs ++ BasisJ240N11D20B320.xs ++ BasisJ240N11D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240N11D20B0.proved BasisJ240N11D20B32.proved) BasisJ240N11D20B64.proved) BasisJ240N11D20B96.proved) BasisJ240N11D20B128.proved) BasisJ240N11D20B160.proved) BasisJ240N11D20B192.proved) BasisJ240N11D20B224.proved) BasisJ240N11D20B256.proved) BasisJ240N11D20B288.proved) BasisJ240N11D20B320.proved) BasisJ240N11D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry264

namespace Joint104.Literal.AngularCompletion.Entry264
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(132460490718172878, 4605986398777176)]
def process := scan 0 225 57 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry264

namespace Joint104.Literal.AngularCompletion.Entry264
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid240.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots240,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid240.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry264
namespace Joint104.Literal.AngularCompletion.Entry264
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries02 bounds02 8 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry264

namespace Joint104.Literal.AngularCompletion.Entry265
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries02[9]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds02[9]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry265
namespace Joint104.Literal.AngularCompletion.Entry265
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240N11D20B0.xs ++ BasisJ240N11D20B32.xs ++ BasisJ240N11D20B64.xs ++ BasisJ240N11D20B96.xs ++ BasisJ240N11D20B128.xs ++ BasisJ240N11D20B160.xs ++ BasisJ240N11D20B192.xs ++ BasisJ240N11D20B224.xs ++ BasisJ240N11D20B256.xs ++ BasisJ240N11D20B288.xs ++ BasisJ240N11D20B320.xs ++ BasisJ240N11D20B352.xs ++ BasisJ240N11D20B384.xs ++ BasisJ240N11D20B416.xs ++ BasisJ240N11D20B448.xs ++ BasisJ240N11D20B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240N11D20B0.proved BasisJ240N11D20B32.proved) BasisJ240N11D20B64.proved) BasisJ240N11D20B96.proved) BasisJ240N11D20B128.proved) BasisJ240N11D20B160.proved) BasisJ240N11D20B192.proved) BasisJ240N11D20B224.proved) BasisJ240N11D20B256.proved) BasisJ240N11D20B288.proved) BasisJ240N11D20B320.proved) BasisJ240N11D20B352.proved) BasisJ240N11D20B384.proved) BasisJ240N11D20B416.proved) BasisJ240N11D20B448.proved) BasisJ240N11D20B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry265

namespace Joint104.Literal.AngularCompletion.Entry265
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(3644341609419058, 2709265433244674)]
def process := scan 0 231 52 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 231 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 231 := both.1
theorem last : terminal angle 231 52 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry265

namespace Joint104.Literal.AngularCompletion.Entry265
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid240.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots240,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid240.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry265
namespace Joint104.Literal.AngularCompletion.Entry265
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries02 bounds02 9 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry265

namespace Joint104.Literal.AngularCompletion.Entry266
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries02[10]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds02[10]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry266
namespace Joint104.Literal.AngularCompletion.Entry266
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240P13D20B0.xs ++ BasisJ240P13D20B32.xs ++ BasisJ240P13D20B64.xs ++ BasisJ240P13D20B96.xs ++ BasisJ240P13D20B128.xs ++ BasisJ240P13D20B160.xs ++ BasisJ240P13D20B192.xs ++ BasisJ240P13D20B224.xs ++ BasisJ240P13D20B256.xs ++ BasisJ240P13D20B288.xs ++ BasisJ240P13D20B320.xs ++ BasisJ240P13D20B352.xs ++ BasisJ240P13D20B384.xs ++ BasisJ240P13D20B416.xs ++ BasisJ240P13D20B448.xs ++ BasisJ240P13D20B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240P13D20B0.proved BasisJ240P13D20B32.proved) BasisJ240P13D20B64.proved) BasisJ240P13D20B96.proved) BasisJ240P13D20B128.proved) BasisJ240P13D20B160.proved) BasisJ240P13D20B192.proved) BasisJ240P13D20B224.proved) BasisJ240P13D20B256.proved) BasisJ240P13D20B288.proved) BasisJ240P13D20B320.proved) BasisJ240P13D20B352.proved) BasisJ240P13D20B384.proved) BasisJ240P13D20B416.proved) BasisJ240P13D20B448.proved) BasisJ240P13D20B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry266

namespace Joint104.Literal.AngularCompletion.Entry266
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(2435201563700037, 352330066798006)]
def process := scan 0 231 52 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 231 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 231 := both.1
theorem last : terminal angle 231 52 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry266

namespace Joint104.Literal.AngularCompletion.Entry266
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid240.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots240,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid240.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry266
namespace Joint104.Literal.AngularCompletion.Entry266
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries02 bounds02 10 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry266

namespace Joint104.Literal.AngularCompletion.Entry267
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries02[11]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds02[11]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry267
namespace Joint104.Literal.AngularCompletion.Entry267
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240P9D1B0.xs ++ BasisJ240P9D1B32.xs ++ BasisJ240P9D1B64.xs ++ BasisJ240P9D1B96.xs ++ BasisJ240P9D1B128.xs ++ BasisJ240P9D1B160.xs ++ BasisJ240P9D1B192.xs ++ BasisJ240P9D1B224.xs ++ BasisJ240P9D1B256.xs ++ BasisJ240P9D1B288.xs ++ BasisJ240P9D1B320.xs ++ BasisJ240P9D1B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240P9D1B0.proved BasisJ240P9D1B32.proved) BasisJ240P9D1B64.proved) BasisJ240P9D1B96.proved) BasisJ240P9D1B128.proved) BasisJ240P9D1B160.proved) BasisJ240P9D1B192.proved) BasisJ240P9D1B224.proved) BasisJ240P9D1B256.proved) BasisJ240P9D1B288.proved) BasisJ240P9D1B320.proved) BasisJ240P9D1B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry267

namespace Joint104.Literal.AngularCompletion.Entry267
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(96251296723187323, 505390576239702)]
def process := scan 0 225 57 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry267

namespace Joint104.Literal.AngularCompletion.Entry267
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid240.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots240,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid240.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry267
namespace Joint104.Literal.AngularCompletion.Entry267
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries02 bounds02 11 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry267

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run264 : Run Joint104.Angular.Entries02 Angular.bounds02 8 4 :=
  (chain (chain (one Entry264.correct) (one Entry265.correct)) (chain (one Entry266.correct) (one Entry267.correct)))
#print axioms run264
end Joint104.Literal.AngularCompletion
