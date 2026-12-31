import Unified.Joint104.Knots315
import Unified.Joint104.Ranges07
import Unified.Joint104.ScanBasisJ315P5D2At0
import Unified.Joint104.ScanBasisJ315P5D2At1
import Unified.Joint104.ScanBasisJ315P9D1At0
import Unified.Joint104.ScanBasisJ315P9D1At1
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry900
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries07[4]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds07[4]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry900
namespace Joint104.Literal.AngularCompletion.Entry900
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315P5D2B0.xs ++ BasisJ315P5D2B32.xs ++ BasisJ315P5D2B64.xs ++ BasisJ315P5D2B96.xs ++ BasisJ315P5D2B128.xs ++ BasisJ315P5D2B160.xs ++ BasisJ315P5D2B192.xs ++ BasisJ315P5D2B224.xs ++ BasisJ315P5D2B256.xs ++ BasisJ315P5D2B288.xs ++ BasisJ315P5D2B320.xs ++ BasisJ315P5D2B352.xs ++ BasisJ315P5D2B384.xs ++ BasisJ315P5D2B416.xs ++ BasisJ315P5D2B448.xs ++ BasisJ315P5D2B480.xs ++ BasisJ315P5D2B512.xs ++ BasisJ315P5D2B544.xs ++ BasisJ315P5D2B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315P5D2B0.proved BasisJ315P5D2B32.proved) BasisJ315P5D2B64.proved) BasisJ315P5D2B96.proved) BasisJ315P5D2B128.proved) BasisJ315P5D2B160.proved) BasisJ315P5D2B192.proved) BasisJ315P5D2B224.proved) BasisJ315P5D2B256.proved) BasisJ315P5D2B288.proved) BasisJ315P5D2B320.proved) BasisJ315P5D2B352.proved) BasisJ315P5D2B384.proved) BasisJ315P5D2B416.proved) BasisJ315P5D2B448.proved) BasisJ315P5D2B480.proved) BasisJ315P5D2B512.proved) BasisJ315P5D2B544.proved) BasisJ315P5D2B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry900

namespace Joint104.Literal.AngularCompletion.Entry900
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(1686333630207888, 2190517359964845)]
def process := scan 0 232 51 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 232 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 232 := both.1
theorem last : terminal angle 232 51 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry900

namespace Joint104.Literal.AngularCompletion.Entry900
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid315.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots315,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid315.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry900
namespace Joint104.Literal.AngularCompletion.Entry900
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries07 bounds07 4 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry900

namespace Joint104.Literal.AngularCompletion.Entry901
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries07[5]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds07[5]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry901
namespace Joint104.Literal.AngularCompletion.Entry901
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315P9D1B0.xs ++ BasisJ315P9D1B32.xs ++ BasisJ315P9D1B64.xs ++ BasisJ315P9D1B96.xs ++ BasisJ315P9D1B128.xs ++ BasisJ315P9D1B160.xs ++ BasisJ315P9D1B192.xs ++ BasisJ315P9D1B224.xs ++ BasisJ315P9D1B256.xs ++ BasisJ315P9D1B288.xs ++ BasisJ315P9D1B320.xs ++ BasisJ315P9D1B352.xs ++ BasisJ315P9D1B384.xs ++ BasisJ315P9D1B416.xs ++ BasisJ315P9D1B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315P9D1B0.proved BasisJ315P9D1B32.proved) BasisJ315P9D1B64.proved) BasisJ315P9D1B96.proved) BasisJ315P9D1B128.proved) BasisJ315P9D1B160.proved) BasisJ315P9D1B192.proved) BasisJ315P9D1B224.proved) BasisJ315P9D1B256.proved) BasisJ315P9D1B288.proved) BasisJ315P9D1B320.proved) BasisJ315P9D1B352.proved) BasisJ315P9D1B384.proved) BasisJ315P9D1B416.proved) BasisJ315P9D1B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry901

namespace Joint104.Literal.AngularCompletion.Entry901
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(99801164313017107, 1245010420391902)]
def process := scan 0 226 57 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry901

namespace Joint104.Literal.AngularCompletion.Entry901
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid315.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots315,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid315.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry901
namespace Joint104.Literal.AngularCompletion.Entry901
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries07 bounds07 5 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry901

namespace Joint104.Literal.AngularCompletion.Entry902
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries07[6]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds07[6]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry902
namespace Joint104.Literal.AngularCompletion.Entry902
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315P9D1B0.xs ++ BasisJ315P9D1B32.xs ++ BasisJ315P9D1B64.xs ++ BasisJ315P9D1B96.xs ++ BasisJ315P9D1B128.xs ++ BasisJ315P9D1B160.xs ++ BasisJ315P9D1B192.xs ++ BasisJ315P9D1B224.xs ++ BasisJ315P9D1B256.xs ++ BasisJ315P9D1B288.xs ++ BasisJ315P9D1B320.xs ++ BasisJ315P9D1B352.xs ++ BasisJ315P9D1B384.xs ++ BasisJ315P9D1B416.xs ++ BasisJ315P9D1B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315P9D1B0.proved BasisJ315P9D1B32.proved) BasisJ315P9D1B64.proved) BasisJ315P9D1B96.proved) BasisJ315P9D1B128.proved) BasisJ315P9D1B160.proved) BasisJ315P9D1B192.proved) BasisJ315P9D1B224.proved) BasisJ315P9D1B256.proved) BasisJ315P9D1B288.proved) BasisJ315P9D1B320.proved) BasisJ315P9D1B352.proved) BasisJ315P9D1B384.proved) BasisJ315P9D1B416.proved) BasisJ315P9D1B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry902

namespace Joint104.Literal.AngularCompletion.Entry902
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(97564841184739401, 1095508194907173)]
def process := scan 0 226 57 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry902

namespace Joint104.Literal.AngularCompletion.Entry902
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid315.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots315,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid315.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry902
namespace Joint104.Literal.AngularCompletion.Entry902
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries07 bounds07 6 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry902

namespace Joint104.Literal.AngularCompletion.Entry903
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries07[7]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds07[7]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry903
namespace Joint104.Literal.AngularCompletion.Entry903
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315P9D1B0.xs ++ BasisJ315P9D1B32.xs ++ BasisJ315P9D1B64.xs ++ BasisJ315P9D1B96.xs ++ BasisJ315P9D1B128.xs ++ BasisJ315P9D1B160.xs ++ BasisJ315P9D1B192.xs ++ BasisJ315P9D1B224.xs ++ BasisJ315P9D1B256.xs ++ BasisJ315P9D1B288.xs ++ BasisJ315P9D1B320.xs ++ BasisJ315P9D1B352.xs ++ BasisJ315P9D1B384.xs ++ BasisJ315P9D1B416.xs ++ BasisJ315P9D1B448.xs ++ BasisJ315P9D1B480.xs ++ BasisJ315P9D1B512.xs ++ BasisJ315P9D1B544.xs ++ BasisJ315P9D1B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315P9D1B0.proved BasisJ315P9D1B32.proved) BasisJ315P9D1B64.proved) BasisJ315P9D1B96.proved) BasisJ315P9D1B128.proved) BasisJ315P9D1B160.proved) BasisJ315P9D1B192.proved) BasisJ315P9D1B224.proved) BasisJ315P9D1B256.proved) BasisJ315P9D1B288.proved) BasisJ315P9D1B320.proved) BasisJ315P9D1B352.proved) BasisJ315P9D1B384.proved) BasisJ315P9D1B416.proved) BasisJ315P9D1B448.proved) BasisJ315P9D1B480.proved) BasisJ315P9D1B512.proved) BasisJ315P9D1B544.proved) BasisJ315P9D1B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry903

namespace Joint104.Literal.AngularCompletion.Entry903
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(1600564322592566, 1445249155257101)]
def process := scan 0 232 51 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 232 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 232 := both.1
theorem last : terminal angle 232 51 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry903

namespace Joint104.Literal.AngularCompletion.Entry903
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid315.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots315,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid315.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry903
namespace Joint104.Literal.AngularCompletion.Entry903
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries07 bounds07 7 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry903

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run900 : Run Joint104.Angular.Entries07 Angular.bounds07 4 4 :=
  (chain (chain (one Entry900.correct) (one Entry901.correct)) (chain (one Entry902.correct) (one Entry903.correct)))
#print axioms run900
end Joint104.Literal.AngularCompletion
