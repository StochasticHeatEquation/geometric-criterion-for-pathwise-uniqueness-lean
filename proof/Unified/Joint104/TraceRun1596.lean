import Unified.Joint104.Knots350
import Unified.Joint104.Ranges12
import Unified.Joint104.ScanBasisJ350N11D20At0
import Unified.Joint104.ScanBasisJ350N11D20At1
import Unified.Joint104.ScanBasisJ350N19D20At0
import Unified.Joint104.ScanBasisJ350P13D20At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1596
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries12[60]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds12[60]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1596
namespace Joint104.Literal.AngularCompletion.Entry1596
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ350N11D20B0.xs ++ BasisJ350N11D20B32.xs ++ BasisJ350N11D20B64.xs ++ BasisJ350N11D20B96.xs ++ BasisJ350N11D20B128.xs ++ BasisJ350N11D20B160.xs ++ BasisJ350N11D20B192.xs ++ BasisJ350N11D20B224.xs ++ BasisJ350N11D20B256.xs ++ BasisJ350N11D20B288.xs ++ BasisJ350N11D20B320.xs ++ BasisJ350N11D20B352.xs ++ BasisJ350N11D20B384.xs ++ BasisJ350N11D20B416.xs ++ BasisJ350N11D20B448.xs ++ BasisJ350N11D20B480.xs ++ BasisJ350N11D20B512.xs ++ BasisJ350N11D20B544.xs ++ BasisJ350N11D20B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ350N11D20B0.proved BasisJ350N11D20B32.proved) BasisJ350N11D20B64.proved) BasisJ350N11D20B96.proved) BasisJ350N11D20B128.proved) BasisJ350N11D20B160.proved) BasisJ350N11D20B192.proved) BasisJ350N11D20B224.proved) BasisJ350N11D20B256.proved) BasisJ350N11D20B288.proved) BasisJ350N11D20B320.proved) BasisJ350N11D20B352.proved) BasisJ350N11D20B384.proved) BasisJ350N11D20B416.proved) BasisJ350N11D20B448.proved) BasisJ350N11D20B480.proved) BasisJ350N11D20B512.proved) BasisJ350N11D20B544.proved) BasisJ350N11D20B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1596

namespace Joint104.Literal.AngularCompletion.Entry1596
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(3458051074112814, 4740187706792844)]
def process := scan 0 231 52 points grid350.pick
def shifts := List.range 1
theorem both : degree 0 points = 231 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 231 := both.1
theorem last : terminal angle 231 52 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1596

namespace Joint104.Literal.AngularCompletion.Entry1596
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid350.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots350,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid350.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1596
namespace Joint104.Literal.AngularCompletion.Entry1596
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries12 bounds12 60 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1596

namespace Joint104.Literal.AngularCompletion.Entry1597
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries12[61]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds12[61]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1597
namespace Joint104.Literal.AngularCompletion.Entry1597
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ350N19D20B0.xs ++ BasisJ350N19D20B32.xs ++ BasisJ350N19D20B64.xs ++ BasisJ350N19D20B96.xs ++ BasisJ350N19D20B128.xs ++ BasisJ350N19D20B160.xs ++ BasisJ350N19D20B192.xs ++ BasisJ350N19D20B224.xs ++ BasisJ350N19D20B256.xs ++ BasisJ350N19D20B288.xs ++ BasisJ350N19D20B320.xs ++ BasisJ350N19D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ350N19D20B0.proved BasisJ350N19D20B32.proved) BasisJ350N19D20B64.proved) BasisJ350N19D20B96.proved) BasisJ350N19D20B128.proved) BasisJ350N19D20B160.proved) BasisJ350N19D20B192.proved) BasisJ350N19D20B224.proved) BasisJ350N19D20B256.proved) BasisJ350N19D20B288.proved) BasisJ350N19D20B320.proved) BasisJ350N19D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1597

namespace Joint104.Literal.AngularCompletion.Entry1597
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(132580065740916602, 1652469698435622)]
def process := scan 0 226 57 points grid350.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1597

namespace Joint104.Literal.AngularCompletion.Entry1597
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid350.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots350,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid350.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1597
namespace Joint104.Literal.AngularCompletion.Entry1597
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries12 bounds12 61 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1597

namespace Joint104.Literal.AngularCompletion.Entry1598
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries12[62]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds12[62]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1598
namespace Joint104.Literal.AngularCompletion.Entry1598
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ350N19D20B0.xs ++ BasisJ350N19D20B32.xs ++ BasisJ350N19D20B64.xs ++ BasisJ350N19D20B96.xs ++ BasisJ350N19D20B128.xs ++ BasisJ350N19D20B160.xs ++ BasisJ350N19D20B192.xs ++ BasisJ350N19D20B224.xs ++ BasisJ350N19D20B256.xs ++ BasisJ350N19D20B288.xs ++ BasisJ350N19D20B320.xs ++ BasisJ350N19D20B352.xs ++ BasisJ350N19D20B384.xs ++ BasisJ350N19D20B416.xs ++ BasisJ350N19D20B448.xs ++ BasisJ350N19D20B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ350N19D20B0.proved BasisJ350N19D20B32.proved) BasisJ350N19D20B64.proved) BasisJ350N19D20B96.proved) BasisJ350N19D20B128.proved) BasisJ350N19D20B160.proved) BasisJ350N19D20B192.proved) BasisJ350N19D20B224.proved) BasisJ350N19D20B256.proved) BasisJ350N19D20B288.proved) BasisJ350N19D20B320.proved) BasisJ350N19D20B352.proved) BasisJ350N19D20B384.proved) BasisJ350N19D20B416.proved) BasisJ350N19D20B448.proved) BasisJ350N19D20B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1598

namespace Joint104.Literal.AngularCompletion.Entry1598
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(70433879949901387, 1647017141153935)]
def process := scan 0 229 56 points grid350.pick
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 56 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1598

namespace Joint104.Literal.AngularCompletion.Entry1598
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid350.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots350,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid350.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1598
namespace Joint104.Literal.AngularCompletion.Entry1598
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries12 bounds12 62 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1598

namespace Joint104.Literal.AngularCompletion.Entry1599
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries12[63]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds12[63]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1599
namespace Joint104.Literal.AngularCompletion.Entry1599
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ350P13D20B0.xs ++ BasisJ350P13D20B32.xs ++ BasisJ350P13D20B64.xs ++ BasisJ350P13D20B96.xs ++ BasisJ350P13D20B128.xs ++ BasisJ350P13D20B160.xs ++ BasisJ350P13D20B192.xs ++ BasisJ350P13D20B224.xs ++ BasisJ350P13D20B256.xs ++ BasisJ350P13D20B288.xs ++ BasisJ350P13D20B320.xs ++ BasisJ350P13D20B352.xs ++ BasisJ350P13D20B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ350P13D20B0.proved BasisJ350P13D20B32.proved) BasisJ350P13D20B64.proved) BasisJ350P13D20B96.proved) BasisJ350P13D20B128.proved) BasisJ350P13D20B160.proved) BasisJ350P13D20B192.proved) BasisJ350P13D20B224.proved) BasisJ350P13D20B256.proved) BasisJ350P13D20B288.proved) BasisJ350P13D20B320.proved) BasisJ350P13D20B352.proved) BasisJ350P13D20B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1599

namespace Joint104.Literal.AngularCompletion.Entry1599
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(11524827111945320, 2823587547784428)]
def process := scan 0 228 54 points grid350.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1599

namespace Joint104.Literal.AngularCompletion.Entry1599
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid350.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots350,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid350.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1599
namespace Joint104.Literal.AngularCompletion.Entry1599
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries12 bounds12 63 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1599

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1596 : Run Joint104.Angular.Entries12 Angular.bounds12 60 4 :=
  (chain (chain (one Entry1596.correct) (one Entry1597.correct)) (chain (one Entry1598.correct) (one Entry1599.correct)))
#print axioms run1596
end Joint104.Literal.AngularCompletion
