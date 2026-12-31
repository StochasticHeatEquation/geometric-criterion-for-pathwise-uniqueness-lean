import Unified.Joint104.Knots340
import Unified.Joint104.Ranges10
import Unified.Joint104.ScanBasisJ340N19D20At0
import Unified.Joint104.ScanBasisJ340N19D20At1
import Unified.Joint104.ScanBasisJ340P13D20At0
import Unified.Joint104.ScanBasisJ340P13D20At1
import Unified.Joint104.ScanBasisJ340P5D2At0
import Unified.Joint104.ScanBasisJ340P5D2At1
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1376
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[96]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[96]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1376
namespace Joint104.Literal.AngularCompletion.Entry1376
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340P13D20B0.xs ++ BasisJ340P13D20B32.xs ++ BasisJ340P13D20B64.xs ++ BasisJ340P13D20B96.xs ++ BasisJ340P13D20B128.xs ++ BasisJ340P13D20B160.xs ++ BasisJ340P13D20B192.xs ++ BasisJ340P13D20B224.xs ++ BasisJ340P13D20B256.xs ++ BasisJ340P13D20B288.xs ++ BasisJ340P13D20B320.xs ++ BasisJ340P13D20B352.xs ++ BasisJ340P13D20B384.xs ++ BasisJ340P13D20B416.xs ++ BasisJ340P13D20B448.xs ++ BasisJ340P13D20B480.xs ++ BasisJ340P13D20B512.xs ++ BasisJ340P13D20B544.xs ++ BasisJ340P13D20B576.xs ++ BasisJ340P13D20B608.xs ++ BasisJ340P13D20B640.xs ++ BasisJ340P13D20B672.xs ++ BasisJ340P13D20B704.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340P13D20B0.proved BasisJ340P13D20B32.proved) BasisJ340P13D20B64.proved) BasisJ340P13D20B96.proved) BasisJ340P13D20B128.proved) BasisJ340P13D20B160.proved) BasisJ340P13D20B192.proved) BasisJ340P13D20B224.proved) BasisJ340P13D20B256.proved) BasisJ340P13D20B288.proved) BasisJ340P13D20B320.proved) BasisJ340P13D20B352.proved) BasisJ340P13D20B384.proved) BasisJ340P13D20B416.proved) BasisJ340P13D20B448.proved) BasisJ340P13D20B480.proved) BasisJ340P13D20B512.proved) BasisJ340P13D20B544.proved) BasisJ340P13D20B576.proved) BasisJ340P13D20B608.proved) BasisJ340P13D20B640.proved) BasisJ340P13D20B672.proved) BasisJ340P13D20B704.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1376

namespace Joint104.Literal.AngularCompletion.Entry1376
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(510082961765468, 4531957584433560)]
def process := scan 0 235 49 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 235 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 235 := both.1
theorem last : terminal angle 235 49 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1376

namespace Joint104.Literal.AngularCompletion.Entry1376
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
end Joint104.Literal.AngularCompletion.Entry1376
namespace Joint104.Literal.AngularCompletion.Entry1376
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 96 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1376

namespace Joint104.Literal.AngularCompletion.Entry1377
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[97]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[97]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1377
namespace Joint104.Literal.AngularCompletion.Entry1377
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340P5D2B0.xs ++ BasisJ340P5D2B32.xs ++ BasisJ340P5D2B64.xs ++ BasisJ340P5D2B96.xs ++ BasisJ340P5D2B128.xs ++ BasisJ340P5D2B160.xs ++ BasisJ340P5D2B192.xs ++ BasisJ340P5D2B224.xs ++ BasisJ340P5D2B256.xs ++ BasisJ340P5D2B288.xs ++ BasisJ340P5D2B320.xs ++ BasisJ340P5D2B352.xs ++ BasisJ340P5D2B384.xs ++ BasisJ340P5D2B416.xs ++ BasisJ340P5D2B448.xs ++ BasisJ340P5D2B480.xs ++ BasisJ340P5D2B512.xs ++ BasisJ340P5D2B544.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340P5D2B0.proved BasisJ340P5D2B32.proved) BasisJ340P5D2B64.proved) BasisJ340P5D2B96.proved) BasisJ340P5D2B128.proved) BasisJ340P5D2B160.proved) BasisJ340P5D2B192.proved) BasisJ340P5D2B224.proved) BasisJ340P5D2B256.proved) BasisJ340P5D2B288.proved) BasisJ340P5D2B320.proved) BasisJ340P5D2B352.proved) BasisJ340P5D2B384.proved) BasisJ340P5D2B416.proved) BasisJ340P5D2B448.proved) BasisJ340P5D2B480.proved) BasisJ340P5D2B512.proved) BasisJ340P5D2B544.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1377

namespace Joint104.Literal.AngularCompletion.Entry1377
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(129777017504677673, 4232177107202573)]
def process := scan 0 227 57 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1377

namespace Joint104.Literal.AngularCompletion.Entry1377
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
end Joint104.Literal.AngularCompletion.Entry1377
namespace Joint104.Literal.AngularCompletion.Entry1377
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 97 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1377

namespace Joint104.Literal.AngularCompletion.Entry1378
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[98]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[98]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1378
namespace Joint104.Literal.AngularCompletion.Entry1378
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340N19D20B0.xs ++ BasisJ340N19D20B32.xs ++ BasisJ340N19D20B64.xs ++ BasisJ340N19D20B96.xs ++ BasisJ340N19D20B128.xs ++ BasisJ340N19D20B160.xs ++ BasisJ340N19D20B192.xs ++ BasisJ340N19D20B224.xs ++ BasisJ340N19D20B256.xs ++ BasisJ340N19D20B288.xs ++ BasisJ340N19D20B320.xs ++ BasisJ340N19D20B352.xs ++ BasisJ340N19D20B384.xs ++ BasisJ340N19D20B416.xs ++ BasisJ340N19D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340N19D20B0.proved BasisJ340N19D20B32.proved) BasisJ340N19D20B64.proved) BasisJ340N19D20B96.proved) BasisJ340N19D20B128.proved) BasisJ340N19D20B160.proved) BasisJ340N19D20B192.proved) BasisJ340N19D20B224.proved) BasisJ340N19D20B256.proved) BasisJ340N19D20B288.proved) BasisJ340N19D20B320.proved) BasisJ340N19D20B352.proved) BasisJ340N19D20B384.proved) BasisJ340N19D20B416.proved) BasisJ340N19D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1378

namespace Joint104.Literal.AngularCompletion.Entry1378
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(134793809208410108, 3161861778667962)]
def process := scan 0 226 57 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1378

namespace Joint104.Literal.AngularCompletion.Entry1378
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
end Joint104.Literal.AngularCompletion.Entry1378
namespace Joint104.Literal.AngularCompletion.Entry1378
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 98 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1378

namespace Joint104.Literal.AngularCompletion.Entry1379
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[99]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[99]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1379
namespace Joint104.Literal.AngularCompletion.Entry1379
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340N19D20B0.xs ++ BasisJ340N19D20B32.xs ++ BasisJ340N19D20B64.xs ++ BasisJ340N19D20B96.xs ++ BasisJ340N19D20B128.xs ++ BasisJ340N19D20B160.xs ++ BasisJ340N19D20B192.xs ++ BasisJ340N19D20B224.xs ++ BasisJ340N19D20B256.xs ++ BasisJ340N19D20B288.xs ++ BasisJ340N19D20B320.xs ++ BasisJ340N19D20B352.xs ++ BasisJ340N19D20B384.xs ++ BasisJ340N19D20B416.xs ++ BasisJ340N19D20B448.xs ++ BasisJ340N19D20B480.xs ++ BasisJ340N19D20B512.xs ++ BasisJ340N19D20B544.xs ++ BasisJ340N19D20B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340N19D20B0.proved BasisJ340N19D20B32.proved) BasisJ340N19D20B64.proved) BasisJ340N19D20B96.proved) BasisJ340N19D20B128.proved) BasisJ340N19D20B160.proved) BasisJ340N19D20B192.proved) BasisJ340N19D20B224.proved) BasisJ340N19D20B256.proved) BasisJ340N19D20B288.proved) BasisJ340N19D20B320.proved) BasisJ340N19D20B352.proved) BasisJ340N19D20B384.proved) BasisJ340N19D20B416.proved) BasisJ340N19D20B448.proved) BasisJ340N19D20B480.proved) BasisJ340N19D20B512.proved) BasisJ340N19D20B544.proved) BasisJ340N19D20B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1379

namespace Joint104.Literal.AngularCompletion.Entry1379
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(8951252033171408, 1736204696423706)]
def process := scan 0 232 53 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 232 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 232 := both.1
theorem last : terminal angle 232 53 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1379

namespace Joint104.Literal.AngularCompletion.Entry1379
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
end Joint104.Literal.AngularCompletion.Entry1379
namespace Joint104.Literal.AngularCompletion.Entry1379
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 99 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1379

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1376 : Run Joint104.Angular.Entries10 Angular.bounds10 96 4 :=
  (chain (chain (one Entry1376.correct) (one Entry1377.correct)) (chain (one Entry1378.correct) (one Entry1379.correct)))
#print axioms run1376
end Joint104.Literal.AngularCompletion
