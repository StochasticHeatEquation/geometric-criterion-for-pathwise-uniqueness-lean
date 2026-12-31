import Unified.Joint104.Knots340
import Unified.Joint104.Ranges10
import Unified.Joint104.ScanBasisJ340N11D20At0
import Unified.Joint104.ScanBasisJ340N11D20At1
import Unified.Joint104.ScanBasisJ340N19D20At0
import Unified.Joint104.ScanBasisJ340N19D20At1
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1372
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[92]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[92]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1372
namespace Joint104.Literal.AngularCompletion.Entry1372
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340N19D20B0.xs ++ BasisJ340N19D20B32.xs ++ BasisJ340N19D20B64.xs ++ BasisJ340N19D20B96.xs ++ BasisJ340N19D20B128.xs ++ BasisJ340N19D20B160.xs ++ BasisJ340N19D20B192.xs ++ BasisJ340N19D20B224.xs ++ BasisJ340N19D20B256.xs ++ BasisJ340N19D20B288.xs ++ BasisJ340N19D20B320.xs ++ BasisJ340N19D20B352.xs ++ BasisJ340N19D20B384.xs ++ BasisJ340N19D20B416.xs ++ BasisJ340N19D20B448.xs ++ BasisJ340N19D20B480.xs ++ BasisJ340N19D20B512.xs ++ BasisJ340N19D20B544.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340N19D20B0.proved BasisJ340N19D20B32.proved) BasisJ340N19D20B64.proved) BasisJ340N19D20B96.proved) BasisJ340N19D20B128.proved) BasisJ340N19D20B160.proved) BasisJ340N19D20B192.proved) BasisJ340N19D20B224.proved) BasisJ340N19D20B256.proved) BasisJ340N19D20B288.proved) BasisJ340N19D20B320.proved) BasisJ340N19D20B352.proved) BasisJ340N19D20B384.proved) BasisJ340N19D20B416.proved) BasisJ340N19D20B448.proved) BasisJ340N19D20B480.proved) BasisJ340N19D20B512.proved) BasisJ340N19D20B544.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1372

namespace Joint104.Literal.AngularCompletion.Entry1372
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(130063881791955784, 4502377397439526)]
def process := scan 0 227 57 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1372

namespace Joint104.Literal.AngularCompletion.Entry1372
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid340.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots340,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid340.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1372
namespace Joint104.Literal.AngularCompletion.Entry1372
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 92 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1372

namespace Joint104.Literal.AngularCompletion.Entry1373
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[93]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[93]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1373
namespace Joint104.Literal.AngularCompletion.Entry1373
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340N19D20B0.xs ++ BasisJ340N19D20B32.xs ++ BasisJ340N19D20B64.xs ++ BasisJ340N19D20B96.xs ++ BasisJ340N19D20B128.xs ++ BasisJ340N19D20B160.xs ++ BasisJ340N19D20B192.xs ++ BasisJ340N19D20B224.xs ++ BasisJ340N19D20B256.xs ++ BasisJ340N19D20B288.xs ++ BasisJ340N19D20B320.xs ++ BasisJ340N19D20B352.xs ++ BasisJ340N19D20B384.xs ++ BasisJ340N19D20B416.xs ++ BasisJ340N19D20B448.xs ++ BasisJ340N19D20B480.xs ++ BasisJ340N19D20B512.xs ++ BasisJ340N19D20B544.xs ++ BasisJ340N19D20B576.xs ++ BasisJ340N19D20B608.xs ++ BasisJ340N19D20B640.xs ++ BasisJ340N19D20B672.xs ++ BasisJ340N19D20B704.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340N19D20B0.proved BasisJ340N19D20B32.proved) BasisJ340N19D20B64.proved) BasisJ340N19D20B96.proved) BasisJ340N19D20B128.proved) BasisJ340N19D20B160.proved) BasisJ340N19D20B192.proved) BasisJ340N19D20B224.proved) BasisJ340N19D20B256.proved) BasisJ340N19D20B288.proved) BasisJ340N19D20B320.proved) BasisJ340N19D20B352.proved) BasisJ340N19D20B384.proved) BasisJ340N19D20B416.proved) BasisJ340N19D20B448.proved) BasisJ340N19D20B480.proved) BasisJ340N19D20B512.proved) BasisJ340N19D20B544.proved) BasisJ340N19D20B576.proved) BasisJ340N19D20B608.proved) BasisJ340N19D20B640.proved) BasisJ340N19D20B672.proved) BasisJ340N19D20B704.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1373

namespace Joint104.Literal.AngularCompletion.Entry1373
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(1118906258375926, 2032105398575592)]
def process := scan 0 235 50 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 235 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 235 := both.1
theorem last : terminal angle 235 50 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1373

namespace Joint104.Literal.AngularCompletion.Entry1373
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid340.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots340,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid340.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1373
namespace Joint104.Literal.AngularCompletion.Entry1373
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 93 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1373

namespace Joint104.Literal.AngularCompletion.Entry1374
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[94]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[94]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1374
namespace Joint104.Literal.AngularCompletion.Entry1374
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340N11D20B0.xs ++ BasisJ340N11D20B32.xs ++ BasisJ340N11D20B64.xs ++ BasisJ340N11D20B96.xs ++ BasisJ340N11D20B128.xs ++ BasisJ340N11D20B160.xs ++ BasisJ340N11D20B192.xs ++ BasisJ340N11D20B224.xs ++ BasisJ340N11D20B256.xs ++ BasisJ340N11D20B288.xs ++ BasisJ340N11D20B320.xs ++ BasisJ340N11D20B352.xs ++ BasisJ340N11D20B384.xs ++ BasisJ340N11D20B416.xs ++ BasisJ340N11D20B448.xs ++ BasisJ340N11D20B480.xs ++ BasisJ340N11D20B512.xs ++ BasisJ340N11D20B544.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340N11D20B0.proved BasisJ340N11D20B32.proved) BasisJ340N11D20B64.proved) BasisJ340N11D20B96.proved) BasisJ340N11D20B128.proved) BasisJ340N11D20B160.proved) BasisJ340N11D20B192.proved) BasisJ340N11D20B224.proved) BasisJ340N11D20B256.proved) BasisJ340N11D20B288.proved) BasisJ340N11D20B320.proved) BasisJ340N11D20B352.proved) BasisJ340N11D20B384.proved) BasisJ340N11D20B416.proved) BasisJ340N11D20B448.proved) BasisJ340N11D20B480.proved) BasisJ340N11D20B512.proved) BasisJ340N11D20B544.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1374

namespace Joint104.Literal.AngularCompletion.Entry1374
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(130331043326547017, 4504428667977390)]
def process := scan 0 227 57 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1374

namespace Joint104.Literal.AngularCompletion.Entry1374
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid340.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots340,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid340.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1374
namespace Joint104.Literal.AngularCompletion.Entry1374
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 94 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1374

namespace Joint104.Literal.AngularCompletion.Entry1375
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[95]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[95]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1375
namespace Joint104.Literal.AngularCompletion.Entry1375
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340N11D20B0.xs ++ BasisJ340N11D20B32.xs ++ BasisJ340N11D20B64.xs ++ BasisJ340N11D20B96.xs ++ BasisJ340N11D20B128.xs ++ BasisJ340N11D20B160.xs ++ BasisJ340N11D20B192.xs ++ BasisJ340N11D20B224.xs ++ BasisJ340N11D20B256.xs ++ BasisJ340N11D20B288.xs ++ BasisJ340N11D20B320.xs ++ BasisJ340N11D20B352.xs ++ BasisJ340N11D20B384.xs ++ BasisJ340N11D20B416.xs ++ BasisJ340N11D20B448.xs ++ BasisJ340N11D20B480.xs ++ BasisJ340N11D20B512.xs ++ BasisJ340N11D20B544.xs ++ BasisJ340N11D20B576.xs ++ BasisJ340N11D20B608.xs ++ BasisJ340N11D20B640.xs ++ BasisJ340N11D20B672.xs ++ BasisJ340N11D20B704.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340N11D20B0.proved BasisJ340N11D20B32.proved) BasisJ340N11D20B64.proved) BasisJ340N11D20B96.proved) BasisJ340N11D20B128.proved) BasisJ340N11D20B160.proved) BasisJ340N11D20B192.proved) BasisJ340N11D20B224.proved) BasisJ340N11D20B256.proved) BasisJ340N11D20B288.proved) BasisJ340N11D20B320.proved) BasisJ340N11D20B352.proved) BasisJ340N11D20B384.proved) BasisJ340N11D20B416.proved) BasisJ340N11D20B448.proved) BasisJ340N11D20B480.proved) BasisJ340N11D20B512.proved) BasisJ340N11D20B544.proved) BasisJ340N11D20B576.proved) BasisJ340N11D20B608.proved) BasisJ340N11D20B640.proved) BasisJ340N11D20B672.proved) BasisJ340N11D20B704.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1375

namespace Joint104.Literal.AngularCompletion.Entry1375
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(510475108578635, 4782417658022225)]
def process := scan 0 235 49 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 235 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 235 := both.1
theorem last : terminal angle 235 49 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1375

namespace Joint104.Literal.AngularCompletion.Entry1375
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid340.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots340,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid340.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1375
namespace Joint104.Literal.AngularCompletion.Entry1375
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 95 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1375

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1372 : Run Joint104.Angular.Entries10 Angular.bounds10 92 4 :=
  (chain (chain (one Entry1372.correct) (one Entry1373.correct)) (chain (one Entry1374.correct) (one Entry1375.correct)))
#print axioms run1372
end Joint104.Literal.AngularCompletion
