import Unified.Joint104.Knots340
import Unified.Joint104.Ranges10
import Unified.Joint104.ScanBasisJ340N11D20At0
import Unified.Joint104.ScanBasisJ340N11D20At1
import Unified.Joint104.ScanBasisJ340P9D1At0
import Unified.Joint104.ScanBasisJ340P9D1At1
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1380
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[100]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[100]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1380
namespace Joint104.Literal.AngularCompletion.Entry1380
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340N11D20B0.xs ++ BasisJ340N11D20B32.xs ++ BasisJ340N11D20B64.xs ++ BasisJ340N11D20B96.xs ++ BasisJ340N11D20B128.xs ++ BasisJ340N11D20B160.xs ++ BasisJ340N11D20B192.xs ++ BasisJ340N11D20B224.xs ++ BasisJ340N11D20B256.xs ++ BasisJ340N11D20B288.xs ++ BasisJ340N11D20B320.xs ++ BasisJ340N11D20B352.xs ++ BasisJ340N11D20B384.xs ++ BasisJ340N11D20B416.xs ++ BasisJ340N11D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340N11D20B0.proved BasisJ340N11D20B32.proved) BasisJ340N11D20B64.proved) BasisJ340N11D20B96.proved) BasisJ340N11D20B128.proved) BasisJ340N11D20B160.proved) BasisJ340N11D20B192.proved) BasisJ340N11D20B224.proved) BasisJ340N11D20B256.proved) BasisJ340N11D20B288.proved) BasisJ340N11D20B320.proved) BasisJ340N11D20B352.proved) BasisJ340N11D20B384.proved) BasisJ340N11D20B416.proved) BasisJ340N11D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1380

namespace Joint104.Literal.AngularCompletion.Entry1380
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(95541167262598329, 2235759239040234)]
def process := scan 0 226 57 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1380

namespace Joint104.Literal.AngularCompletion.Entry1380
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
end Joint104.Literal.AngularCompletion.Entry1380
namespace Joint104.Literal.AngularCompletion.Entry1380
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 100 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1380

namespace Joint104.Literal.AngularCompletion.Entry1381
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[101]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[101]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1381
namespace Joint104.Literal.AngularCompletion.Entry1381
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340N11D20B0.xs ++ BasisJ340N11D20B32.xs ++ BasisJ340N11D20B64.xs ++ BasisJ340N11D20B96.xs ++ BasisJ340N11D20B128.xs ++ BasisJ340N11D20B160.xs ++ BasisJ340N11D20B192.xs ++ BasisJ340N11D20B224.xs ++ BasisJ340N11D20B256.xs ++ BasisJ340N11D20B288.xs ++ BasisJ340N11D20B320.xs ++ BasisJ340N11D20B352.xs ++ BasisJ340N11D20B384.xs ++ BasisJ340N11D20B416.xs ++ BasisJ340N11D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340N11D20B0.proved BasisJ340N11D20B32.proved) BasisJ340N11D20B64.proved) BasisJ340N11D20B96.proved) BasisJ340N11D20B128.proved) BasisJ340N11D20B160.proved) BasisJ340N11D20B192.proved) BasisJ340N11D20B224.proved) BasisJ340N11D20B256.proved) BasisJ340N11D20B288.proved) BasisJ340N11D20B320.proved) BasisJ340N11D20B352.proved) BasisJ340N11D20B384.proved) BasisJ340N11D20B416.proved) BasisJ340N11D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1381

namespace Joint104.Literal.AngularCompletion.Entry1381
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(93050132740630946, 1500423834201059)]
def process := scan 0 226 57 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1381

namespace Joint104.Literal.AngularCompletion.Entry1381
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
end Joint104.Literal.AngularCompletion.Entry1381
namespace Joint104.Literal.AngularCompletion.Entry1381
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 101 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1381

namespace Joint104.Literal.AngularCompletion.Entry1382
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[102]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[102]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1382
namespace Joint104.Literal.AngularCompletion.Entry1382
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340N11D20B0.xs ++ BasisJ340N11D20B32.xs ++ BasisJ340N11D20B64.xs ++ BasisJ340N11D20B96.xs ++ BasisJ340N11D20B128.xs ++ BasisJ340N11D20B160.xs ++ BasisJ340N11D20B192.xs ++ BasisJ340N11D20B224.xs ++ BasisJ340N11D20B256.xs ++ BasisJ340N11D20B288.xs ++ BasisJ340N11D20B320.xs ++ BasisJ340N11D20B352.xs ++ BasisJ340N11D20B384.xs ++ BasisJ340N11D20B416.xs ++ BasisJ340N11D20B448.xs ++ BasisJ340N11D20B480.xs ++ BasisJ340N11D20B512.xs ++ BasisJ340N11D20B544.xs ++ BasisJ340N11D20B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340N11D20B0.proved BasisJ340N11D20B32.proved) BasisJ340N11D20B64.proved) BasisJ340N11D20B96.proved) BasisJ340N11D20B128.proved) BasisJ340N11D20B160.proved) BasisJ340N11D20B192.proved) BasisJ340N11D20B224.proved) BasisJ340N11D20B256.proved) BasisJ340N11D20B288.proved) BasisJ340N11D20B320.proved) BasisJ340N11D20B352.proved) BasisJ340N11D20B384.proved) BasisJ340N11D20B416.proved) BasisJ340N11D20B448.proved) BasisJ340N11D20B480.proved) BasisJ340N11D20B512.proved) BasisJ340N11D20B544.proved) BasisJ340N11D20B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1382

namespace Joint104.Literal.AngularCompletion.Entry1382
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(1736674412206409, 4940957497816328)]
def process := scan 0 232 51 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 232 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 232 := both.1
theorem last : terminal angle 232 51 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1382

namespace Joint104.Literal.AngularCompletion.Entry1382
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
end Joint104.Literal.AngularCompletion.Entry1382
namespace Joint104.Literal.AngularCompletion.Entry1382
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 102 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1382

namespace Joint104.Literal.AngularCompletion.Entry1383
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[103]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[103]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1383
namespace Joint104.Literal.AngularCompletion.Entry1383
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340P9D1B0.xs ++ BasisJ340P9D1B32.xs ++ BasisJ340P9D1B64.xs ++ BasisJ340P9D1B96.xs ++ BasisJ340P9D1B128.xs ++ BasisJ340P9D1B160.xs ++ BasisJ340P9D1B192.xs ++ BasisJ340P9D1B224.xs ++ BasisJ340P9D1B256.xs ++ BasisJ340P9D1B288.xs ++ BasisJ340P9D1B320.xs ++ BasisJ340P9D1B352.xs ++ BasisJ340P9D1B384.xs ++ BasisJ340P9D1B416.xs ++ BasisJ340P9D1B448.xs ++ BasisJ340P9D1B480.xs ++ BasisJ340P9D1B512.xs ++ BasisJ340P9D1B544.xs ++ BasisJ340P9D1B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340P9D1B0.proved BasisJ340P9D1B32.proved) BasisJ340P9D1B64.proved) BasisJ340P9D1B96.proved) BasisJ340P9D1B128.proved) BasisJ340P9D1B160.proved) BasisJ340P9D1B192.proved) BasisJ340P9D1B224.proved) BasisJ340P9D1B256.proved) BasisJ340P9D1B288.proved) BasisJ340P9D1B320.proved) BasisJ340P9D1B352.proved) BasisJ340P9D1B384.proved) BasisJ340P9D1B416.proved) BasisJ340P9D1B448.proved) BasisJ340P9D1B480.proved) BasisJ340P9D1B512.proved) BasisJ340P9D1B544.proved) BasisJ340P9D1B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1383

namespace Joint104.Literal.AngularCompletion.Entry1383
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(1409871632378999, 1021720755656636)]
def process := scan 0 232 51 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 232 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 232 := both.1
theorem last : terminal angle 232 51 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1383

namespace Joint104.Literal.AngularCompletion.Entry1383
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
end Joint104.Literal.AngularCompletion.Entry1383
namespace Joint104.Literal.AngularCompletion.Entry1383
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 103 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1383

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1380 : Run Joint104.Angular.Entries10 Angular.bounds10 100 4 :=
  (chain (chain (one Entry1380.correct) (one Entry1381.correct)) (chain (one Entry1382.correct) (one Entry1383.correct)))
#print axioms run1380
end Joint104.Literal.AngularCompletion
