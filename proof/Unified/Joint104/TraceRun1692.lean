import Unified.Joint104.Knots372
import Unified.Joint104.Ranges13
import Unified.Joint104.ScanBasisJ372N11D20At0
import Unified.Joint104.ScanBasisJ372N11D20At1
import Unified.Joint104.ScanBasisJ372N19D20At0
import Unified.Joint104.ScanBasisJ372P5D2At0
import Unified.Joint104.ScanBasisJ372P5D2At1
import Unified.Joint104.ScanBasisJ372P9D1At0
import Unified.Joint104.ScanBasisJ372P9D1At1
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1692
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries13[28]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds13[28]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1692
namespace Joint104.Literal.AngularCompletion.Entry1692
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ372N11D20B0.xs ++ BasisJ372N11D20B32.xs ++ BasisJ372N11D20B64.xs ++ BasisJ372N11D20B96.xs ++ BasisJ372N11D20B128.xs ++ BasisJ372N11D20B160.xs ++ BasisJ372N11D20B192.xs ++ BasisJ372N11D20B224.xs ++ BasisJ372N11D20B256.xs ++ BasisJ372N11D20B288.xs ++ BasisJ372N11D20B320.xs ++ BasisJ372N11D20B352.xs ++ BasisJ372N11D20B384.xs ++ BasisJ372N11D20B416.xs ++ BasisJ372N11D20B448.xs ++ BasisJ372N11D20B480.xs ++ BasisJ372N11D20B512.xs ++ BasisJ372N11D20B544.xs ++ BasisJ372N11D20B576.xs ++ BasisJ372N11D20B608.xs ++ BasisJ372N11D20B640.xs ++ BasisJ372N11D20B672.xs ++ BasisJ372N11D20B704.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ372N11D20B0.proved BasisJ372N11D20B32.proved) BasisJ372N11D20B64.proved) BasisJ372N11D20B96.proved) BasisJ372N11D20B128.proved) BasisJ372N11D20B160.proved) BasisJ372N11D20B192.proved) BasisJ372N11D20B224.proved) BasisJ372N11D20B256.proved) BasisJ372N11D20B288.proved) BasisJ372N11D20B320.proved) BasisJ372N11D20B352.proved) BasisJ372N11D20B384.proved) BasisJ372N11D20B416.proved) BasisJ372N11D20B448.proved) BasisJ372N11D20B480.proved) BasisJ372N11D20B512.proved) BasisJ372N11D20B544.proved) BasisJ372N11D20B576.proved) BasisJ372N11D20B608.proved) BasisJ372N11D20B640.proved) BasisJ372N11D20B672.proved) BasisJ372N11D20B704.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1692

namespace Joint104.Literal.AngularCompletion.Entry1692
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(800781639635494, 2438232253654552)]
def process := scan 0 234 50 points grid372.pick
def shifts := List.range 1
theorem both : degree 0 points = 234 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 234 := both.1
theorem last : terminal angle 234 50 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1692

namespace Joint104.Literal.AngularCompletion.Entry1692
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid372.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots372,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid372.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1692
namespace Joint104.Literal.AngularCompletion.Entry1692
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries13 bounds13 28 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1692

namespace Joint104.Literal.AngularCompletion.Entry1693
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries13[29]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds13[29]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1693
namespace Joint104.Literal.AngularCompletion.Entry1693
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ372P5D2B0.xs ++ BasisJ372P5D2B32.xs ++ BasisJ372P5D2B64.xs ++ BasisJ372P5D2B96.xs ++ BasisJ372P5D2B128.xs ++ BasisJ372P5D2B160.xs ++ BasisJ372P5D2B192.xs ++ BasisJ372P5D2B224.xs ++ BasisJ372P5D2B256.xs ++ BasisJ372P5D2B288.xs ++ BasisJ372P5D2B320.xs ++ BasisJ372P5D2B352.xs ++ BasisJ372P5D2B384.xs ++ BasisJ372P5D2B416.xs ++ BasisJ372P5D2B448.xs ++ BasisJ372P5D2B480.xs ++ BasisJ372P5D2B512.xs ++ BasisJ372P5D2B544.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ372P5D2B0.proved BasisJ372P5D2B32.proved) BasisJ372P5D2B64.proved) BasisJ372P5D2B96.proved) BasisJ372P5D2B128.proved) BasisJ372P5D2B160.proved) BasisJ372P5D2B192.proved) BasisJ372P5D2B224.proved) BasisJ372P5D2B256.proved) BasisJ372P5D2B288.proved) BasisJ372P5D2B320.proved) BasisJ372P5D2B352.proved) BasisJ372P5D2B384.proved) BasisJ372P5D2B416.proved) BasisJ372P5D2B448.proved) BasisJ372P5D2B480.proved) BasisJ372P5D2B512.proved) BasisJ372P5D2B544.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1693

namespace Joint104.Literal.AngularCompletion.Entry1693
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(101722225460396897, 1987304891205810)]
def process := scan 0 227 57 points grid372.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1693

namespace Joint104.Literal.AngularCompletion.Entry1693
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid372.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots372,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid372.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1693
namespace Joint104.Literal.AngularCompletion.Entry1693
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries13 bounds13 29 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1693

namespace Joint104.Literal.AngularCompletion.Entry1694
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries13[30]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds13[30]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1694
namespace Joint104.Literal.AngularCompletion.Entry1694
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ372P9D1B0.xs ++ BasisJ372P9D1B32.xs ++ BasisJ372P9D1B64.xs ++ BasisJ372P9D1B96.xs ++ BasisJ372P9D1B128.xs ++ BasisJ372P9D1B160.xs ++ BasisJ372P9D1B192.xs ++ BasisJ372P9D1B224.xs ++ BasisJ372P9D1B256.xs ++ BasisJ372P9D1B288.xs ++ BasisJ372P9D1B320.xs ++ BasisJ372P9D1B352.xs ++ BasisJ372P9D1B384.xs ++ BasisJ372P9D1B416.xs ++ BasisJ372P9D1B448.xs ++ BasisJ372P9D1B480.xs ++ BasisJ372P9D1B512.xs ++ BasisJ372P9D1B544.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ372P9D1B0.proved BasisJ372P9D1B32.proved) BasisJ372P9D1B64.proved) BasisJ372P9D1B96.proved) BasisJ372P9D1B128.proved) BasisJ372P9D1B160.proved) BasisJ372P9D1B192.proved) BasisJ372P9D1B224.proved) BasisJ372P9D1B256.proved) BasisJ372P9D1B288.proved) BasisJ372P9D1B320.proved) BasisJ372P9D1B352.proved) BasisJ372P9D1B384.proved) BasisJ372P9D1B416.proved) BasisJ372P9D1B448.proved) BasisJ372P9D1B480.proved) BasisJ372P9D1B512.proved) BasisJ372P9D1B544.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1694

namespace Joint104.Literal.AngularCompletion.Entry1694
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(101255919173513300, 1863808221281296)]
def process := scan 0 227 57 points grid372.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1694

namespace Joint104.Literal.AngularCompletion.Entry1694
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid372.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots372,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid372.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1694
namespace Joint104.Literal.AngularCompletion.Entry1694
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries13 bounds13 30 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1694

namespace Joint104.Literal.AngularCompletion.Entry1695
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries13[31]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds13[31]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1695
namespace Joint104.Literal.AngularCompletion.Entry1695
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ372N19D20B0.xs ++ BasisJ372N19D20B32.xs ++ BasisJ372N19D20B64.xs ++ BasisJ372N19D20B96.xs ++ BasisJ372N19D20B128.xs ++ BasisJ372N19D20B160.xs ++ BasisJ372N19D20B192.xs ++ BasisJ372N19D20B224.xs ++ BasisJ372N19D20B256.xs ++ BasisJ372N19D20B288.xs ++ BasisJ372N19D20B320.xs ++ BasisJ372N19D20B352.xs ++ BasisJ372N19D20B384.xs ++ BasisJ372N19D20B416.xs ++ BasisJ372N19D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ372N19D20B0.proved BasisJ372N19D20B32.proved) BasisJ372N19D20B64.proved) BasisJ372N19D20B96.proved) BasisJ372N19D20B128.proved) BasisJ372N19D20B160.proved) BasisJ372N19D20B192.proved) BasisJ372N19D20B224.proved) BasisJ372N19D20B256.proved) BasisJ372N19D20B288.proved) BasisJ372N19D20B320.proved) BasisJ372N19D20B352.proved) BasisJ372N19D20B384.proved) BasisJ372N19D20B416.proved) BasisJ372N19D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1695

namespace Joint104.Literal.AngularCompletion.Entry1695
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(127945092282401533, 2591828571175652)]
def process := scan 0 226 57 points grid372.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1695

namespace Joint104.Literal.AngularCompletion.Entry1695
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid372.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots372,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid372.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1695
namespace Joint104.Literal.AngularCompletion.Entry1695
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries13 bounds13 31 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1695

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1692 : Run Joint104.Angular.Entries13 Angular.bounds13 28 4 :=
  (chain (chain (one Entry1692.correct) (one Entry1693.correct)) (chain (one Entry1694.correct) (one Entry1695.correct)))
#print axioms run1692
end Joint104.Literal.AngularCompletion
