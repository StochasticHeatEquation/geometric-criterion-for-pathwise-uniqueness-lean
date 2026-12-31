import Unified.Joint104.Knots240
import Unified.Joint104.Ranges02
import Unified.Joint104.ScanBasisJ240N11D20At0
import Unified.Joint104.ScanBasisJ240N19D20At0
import Unified.Joint104.ScanBasisJ240P9D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry260
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries02[4]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds02[4]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry260
namespace Joint104.Literal.AngularCompletion.Entry260
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240P9D1B0.xs ++ BasisJ240P9D1B32.xs ++ BasisJ240P9D1B64.xs ++ BasisJ240P9D1B96.xs ++ BasisJ240P9D1B128.xs ++ BasisJ240P9D1B160.xs ++ BasisJ240P9D1B192.xs ++ BasisJ240P9D1B224.xs ++ BasisJ240P9D1B256.xs ++ BasisJ240P9D1B288.xs ++ BasisJ240P9D1B320.xs ++ BasisJ240P9D1B352.xs ++ BasisJ240P9D1B384.xs ++ BasisJ240P9D1B416.xs ++ BasisJ240P9D1B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240P9D1B0.proved BasisJ240P9D1B32.proved) BasisJ240P9D1B64.proved) BasisJ240P9D1B96.proved) BasisJ240P9D1B128.proved) BasisJ240P9D1B160.proved) BasisJ240P9D1B192.proved) BasisJ240P9D1B224.proved) BasisJ240P9D1B256.proved) BasisJ240P9D1B288.proved) BasisJ240P9D1B320.proved) BasisJ240P9D1B352.proved) BasisJ240P9D1B384.proved) BasisJ240P9D1B416.proved) BasisJ240P9D1B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry260

namespace Joint104.Literal.AngularCompletion.Entry260
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(75007278137850679, 152885878766482)]
def process := scan 0 227 57 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry260

namespace Joint104.Literal.AngularCompletion.Entry260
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
end Joint104.Literal.AngularCompletion.Entry260
namespace Joint104.Literal.AngularCompletion.Entry260
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries02 bounds02 4 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry260

namespace Joint104.Literal.AngularCompletion.Entry261
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries02[5]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds02[5]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry261
namespace Joint104.Literal.AngularCompletion.Entry261
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240N19D20B0.xs ++ BasisJ240N19D20B32.xs ++ BasisJ240N19D20B64.xs ++ BasisJ240N19D20B96.xs ++ BasisJ240N19D20B128.xs ++ BasisJ240N19D20B160.xs ++ BasisJ240N19D20B192.xs ++ BasisJ240N19D20B224.xs ++ BasisJ240N19D20B256.xs ++ BasisJ240N19D20B288.xs ++ BasisJ240N19D20B320.xs ++ BasisJ240N19D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240N19D20B0.proved BasisJ240N19D20B32.proved) BasisJ240N19D20B64.proved) BasisJ240N19D20B96.proved) BasisJ240N19D20B128.proved) BasisJ240N19D20B160.proved) BasisJ240N19D20B192.proved) BasisJ240N19D20B224.proved) BasisJ240N19D20B256.proved) BasisJ240N19D20B288.proved) BasisJ240N19D20B320.proved) BasisJ240N19D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry261

namespace Joint104.Literal.AngularCompletion.Entry261
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(80713061974437345, 82107063373864)]
def process := scan 0 227 57 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry261

namespace Joint104.Literal.AngularCompletion.Entry261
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
end Joint104.Literal.AngularCompletion.Entry261
namespace Joint104.Literal.AngularCompletion.Entry261
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries02 bounds02 5 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry261

namespace Joint104.Literal.AngularCompletion.Entry262
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries02[6]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds02[6]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry262
namespace Joint104.Literal.AngularCompletion.Entry262
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240N19D20B0.xs ++ BasisJ240N19D20B32.xs ++ BasisJ240N19D20B64.xs ++ BasisJ240N19D20B96.xs ++ BasisJ240N19D20B128.xs ++ BasisJ240N19D20B160.xs ++ BasisJ240N19D20B192.xs ++ BasisJ240N19D20B224.xs ++ BasisJ240N19D20B256.xs ++ BasisJ240N19D20B288.xs ++ BasisJ240N19D20B320.xs ++ BasisJ240N19D20B352.xs ++ BasisJ240N19D20B384.xs ++ BasisJ240N19D20B416.xs ++ BasisJ240N19D20B448.xs ++ BasisJ240N19D20B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240N19D20B0.proved BasisJ240N19D20B32.proved) BasisJ240N19D20B64.proved) BasisJ240N19D20B96.proved) BasisJ240N19D20B128.proved) BasisJ240N19D20B160.proved) BasisJ240N19D20B192.proved) BasisJ240N19D20B224.proved) BasisJ240N19D20B256.proved) BasisJ240N19D20B288.proved) BasisJ240N19D20B320.proved) BasisJ240N19D20B352.proved) BasisJ240N19D20B384.proved) BasisJ240N19D20B416.proved) BasisJ240N19D20B448.proved) BasisJ240N19D20B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry262

namespace Joint104.Literal.AngularCompletion.Entry262
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(21439623585048901, 96855532586902)]
def process := scan 0 231 55 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 231 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 231 := both.1
theorem last : terminal angle 231 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry262

namespace Joint104.Literal.AngularCompletion.Entry262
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
end Joint104.Literal.AngularCompletion.Entry262
namespace Joint104.Literal.AngularCompletion.Entry262
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries02 bounds02 6 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry262

namespace Joint104.Literal.AngularCompletion.Entry263
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries02[7]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds02[7]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry263
namespace Joint104.Literal.AngularCompletion.Entry263
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240N11D20B0.xs ++ BasisJ240N11D20B32.xs ++ BasisJ240N11D20B64.xs ++ BasisJ240N11D20B96.xs ++ BasisJ240N11D20B128.xs ++ BasisJ240N11D20B160.xs ++ BasisJ240N11D20B192.xs ++ BasisJ240N11D20B224.xs ++ BasisJ240N11D20B256.xs ++ BasisJ240N11D20B288.xs ++ BasisJ240N11D20B320.xs ++ BasisJ240N11D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240N11D20B0.proved BasisJ240N11D20B32.proved) BasisJ240N11D20B64.proved) BasisJ240N11D20B96.proved) BasisJ240N11D20B128.proved) BasisJ240N11D20B160.proved) BasisJ240N11D20B192.proved) BasisJ240N11D20B224.proved) BasisJ240N11D20B256.proved) BasisJ240N11D20B288.proved) BasisJ240N11D20B320.proved) BasisJ240N11D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry263

namespace Joint104.Literal.AngularCompletion.Entry263
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(74053614935931252, 446517259050110)]
def process := scan 0 226 57 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry263

namespace Joint104.Literal.AngularCompletion.Entry263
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
end Joint104.Literal.AngularCompletion.Entry263
namespace Joint104.Literal.AngularCompletion.Entry263
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries02 bounds02 7 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry263

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run260 : Run Joint104.Angular.Entries02 Angular.bounds02 4 4 :=
  (chain (chain (one Entry260.correct) (one Entry261.correct)) (chain (one Entry262.correct) (one Entry263.correct)))
#print axioms run260
end Joint104.Literal.AngularCompletion
