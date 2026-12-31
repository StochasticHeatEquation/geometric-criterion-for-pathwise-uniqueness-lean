import Unified.Joint104.Knots240
import Unified.Joint104.Ranges02
import Unified.Joint104.ScanBasisJ240N11D20At0
import Unified.Joint104.ScanBasisJ240N11D20At1
import Unified.Joint104.ScanBasisJ240N19D20At0
import Unified.Joint104.ScanBasisJ240N19D20At1
import Unified.Joint104.ScanBasisJ240P5D2At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry256
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries02[0]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds02[0]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry256
namespace Joint104.Literal.AngularCompletion.Entry256
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240N19D20B0.xs ++ BasisJ240N19D20B32.xs ++ BasisJ240N19D20B64.xs ++ BasisJ240N19D20B96.xs ++ BasisJ240N19D20B128.xs ++ BasisJ240N19D20B160.xs ++ BasisJ240N19D20B192.xs ++ BasisJ240N19D20B224.xs ++ BasisJ240N19D20B256.xs ++ BasisJ240N19D20B288.xs ++ BasisJ240N19D20B320.xs ++ BasisJ240N19D20B352.xs ++ BasisJ240N19D20B384.xs ++ BasisJ240N19D20B416.xs ++ BasisJ240N19D20B448.xs ++ BasisJ240N19D20B480.xs ++ BasisJ240N19D20B512.xs ++ BasisJ240N19D20B544.xs ++ BasisJ240N19D20B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240N19D20B0.proved BasisJ240N19D20B32.proved) BasisJ240N19D20B64.proved) BasisJ240N19D20B96.proved) BasisJ240N19D20B128.proved) BasisJ240N19D20B160.proved) BasisJ240N19D20B192.proved) BasisJ240N19D20B224.proved) BasisJ240N19D20B256.proved) BasisJ240N19D20B288.proved) BasisJ240N19D20B320.proved) BasisJ240N19D20B352.proved) BasisJ240N19D20B384.proved) BasisJ240N19D20B416.proved) BasisJ240N19D20B448.proved) BasisJ240N19D20B480.proved) BasisJ240N19D20B512.proved) BasisJ240N19D20B544.proved) BasisJ240N19D20B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry256

namespace Joint104.Literal.AngularCompletion.Entry256
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(5359904196069807, 97383726782734)]
def process := scan 0 233 53 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 233 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 233 := both.1
theorem last : terminal angle 233 53 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry256

namespace Joint104.Literal.AngularCompletion.Entry256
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
end Joint104.Literal.AngularCompletion.Entry256
namespace Joint104.Literal.AngularCompletion.Entry256
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries02 bounds02 0 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry256

namespace Joint104.Literal.AngularCompletion.Entry257
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries02[1]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds02[1]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry257
namespace Joint104.Literal.AngularCompletion.Entry257
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240N11D20B0.xs ++ BasisJ240N11D20B32.xs ++ BasisJ240N11D20B64.xs ++ BasisJ240N11D20B96.xs ++ BasisJ240N11D20B128.xs ++ BasisJ240N11D20B160.xs ++ BasisJ240N11D20B192.xs ++ BasisJ240N11D20B224.xs ++ BasisJ240N11D20B256.xs ++ BasisJ240N11D20B288.xs ++ BasisJ240N11D20B320.xs ++ BasisJ240N11D20B352.xs ++ BasisJ240N11D20B384.xs ++ BasisJ240N11D20B416.xs ++ BasisJ240N11D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240N11D20B0.proved BasisJ240N11D20B32.proved) BasisJ240N11D20B64.proved) BasisJ240N11D20B96.proved) BasisJ240N11D20B128.proved) BasisJ240N11D20B160.proved) BasisJ240N11D20B192.proved) BasisJ240N11D20B224.proved) BasisJ240N11D20B256.proved) BasisJ240N11D20B288.proved) BasisJ240N11D20B320.proved) BasisJ240N11D20B352.proved) BasisJ240N11D20B384.proved) BasisJ240N11D20B416.proved) BasisJ240N11D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry257

namespace Joint104.Literal.AngularCompletion.Entry257
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(79991830938092451, 263630426785188)]
def process := scan 0 227 57 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry257

namespace Joint104.Literal.AngularCompletion.Entry257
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
end Joint104.Literal.AngularCompletion.Entry257
namespace Joint104.Literal.AngularCompletion.Entry257
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries02 bounds02 1 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry257

namespace Joint104.Literal.AngularCompletion.Entry258
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries02[2]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds02[2]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry258
namespace Joint104.Literal.AngularCompletion.Entry258
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240N11D20B0.xs ++ BasisJ240N11D20B32.xs ++ BasisJ240N11D20B64.xs ++ BasisJ240N11D20B96.xs ++ BasisJ240N11D20B128.xs ++ BasisJ240N11D20B160.xs ++ BasisJ240N11D20B192.xs ++ BasisJ240N11D20B224.xs ++ BasisJ240N11D20B256.xs ++ BasisJ240N11D20B288.xs ++ BasisJ240N11D20B320.xs ++ BasisJ240N11D20B352.xs ++ BasisJ240N11D20B384.xs ++ BasisJ240N11D20B416.xs ++ BasisJ240N11D20B448.xs ++ BasisJ240N11D20B480.xs ++ BasisJ240N11D20B512.xs ++ BasisJ240N11D20B544.xs ++ BasisJ240N11D20B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240N11D20B0.proved BasisJ240N11D20B32.proved) BasisJ240N11D20B64.proved) BasisJ240N11D20B96.proved) BasisJ240N11D20B128.proved) BasisJ240N11D20B160.proved) BasisJ240N11D20B192.proved) BasisJ240N11D20B224.proved) BasisJ240N11D20B256.proved) BasisJ240N11D20B288.proved) BasisJ240N11D20B320.proved) BasisJ240N11D20B352.proved) BasisJ240N11D20B384.proved) BasisJ240N11D20B416.proved) BasisJ240N11D20B448.proved) BasisJ240N11D20B480.proved) BasisJ240N11D20B512.proved) BasisJ240N11D20B544.proved) BasisJ240N11D20B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry258

namespace Joint104.Literal.AngularCompletion.Entry258
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(1310603125006639, 446335918222040)]
def process := scan 0 233 51 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 233 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 233 := both.1
theorem last : terminal angle 233 51 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry258

namespace Joint104.Literal.AngularCompletion.Entry258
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
end Joint104.Literal.AngularCompletion.Entry258
namespace Joint104.Literal.AngularCompletion.Entry258
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries02 bounds02 2 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry258

namespace Joint104.Literal.AngularCompletion.Entry259
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries02[3]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds02[3]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry259
namespace Joint104.Literal.AngularCompletion.Entry259
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240P5D2B0.xs ++ BasisJ240P5D2B32.xs ++ BasisJ240P5D2B64.xs ++ BasisJ240P5D2B96.xs ++ BasisJ240P5D2B128.xs ++ BasisJ240P5D2B160.xs ++ BasisJ240P5D2B192.xs ++ BasisJ240P5D2B224.xs ++ BasisJ240P5D2B256.xs ++ BasisJ240P5D2B288.xs ++ BasisJ240P5D2B320.xs ++ BasisJ240P5D2B352.xs ++ BasisJ240P5D2B384.xs ++ BasisJ240P5D2B416.xs ++ BasisJ240P5D2B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240P5D2B0.proved BasisJ240P5D2B32.proved) BasisJ240P5D2B64.proved) BasisJ240P5D2B96.proved) BasisJ240P5D2B128.proved) BasisJ240P5D2B160.proved) BasisJ240P5D2B192.proved) BasisJ240P5D2B224.proved) BasisJ240P5D2B256.proved) BasisJ240P5D2B288.proved) BasisJ240P5D2B320.proved) BasisJ240P5D2B352.proved) BasisJ240P5D2B384.proved) BasisJ240P5D2B416.proved) BasisJ240P5D2B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry259

namespace Joint104.Literal.AngularCompletion.Entry259
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(78244245664890240, 213124106686752)]
def process := scan 0 227 57 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry259

namespace Joint104.Literal.AngularCompletion.Entry259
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
end Joint104.Literal.AngularCompletion.Entry259
namespace Joint104.Literal.AngularCompletion.Entry259
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries02 bounds02 3 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry259

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run256 : Run Joint104.Angular.Entries02 Angular.bounds02 0 4 :=
  (chain (chain (one Entry256.correct) (one Entry257.correct)) (chain (one Entry258.correct) (one Entry259.correct)))
#print axioms run256
end Joint104.Literal.AngularCompletion
