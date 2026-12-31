import Unified.Joint104.Knots350
import Unified.Joint104.Ranges12
import Unified.Joint104.ScanBasisJ350N19D20At0
import Unified.Joint104.ScanBasisJ350N19D20At1
import Unified.Joint104.ScanBasisJ350P0D1At0
import Unified.Joint104.ScanBasisJ350P0D1At1
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1588
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries12[52]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds12[52]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1588
namespace Joint104.Literal.AngularCompletion.Entry1588
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ350P0D1B0.xs ++ BasisJ350P0D1B32.xs ++ BasisJ350P0D1B64.xs ++ BasisJ350P0D1B96.xs ++ BasisJ350P0D1B128.xs ++ BasisJ350P0D1B160.xs ++ BasisJ350P0D1B192.xs ++ BasisJ350P0D1B224.xs ++ BasisJ350P0D1B256.xs ++ BasisJ350P0D1B288.xs ++ BasisJ350P0D1B320.xs ++ BasisJ350P0D1B352.xs ++ BasisJ350P0D1B384.xs ++ BasisJ350P0D1B416.xs ++ BasisJ350P0D1B448.xs ++ BasisJ350P0D1B480.xs ++ BasisJ350P0D1B512.xs ++ BasisJ350P0D1B544.xs ++ BasisJ350P0D1B576.xs ++ BasisJ350P0D1B608.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ350P0D1B0.proved BasisJ350P0D1B32.proved) BasisJ350P0D1B64.proved) BasisJ350P0D1B96.proved) BasisJ350P0D1B128.proved) BasisJ350P0D1B160.proved) BasisJ350P0D1B192.proved) BasisJ350P0D1B224.proved) BasisJ350P0D1B256.proved) BasisJ350P0D1B288.proved) BasisJ350P0D1B320.proved) BasisJ350P0D1B352.proved) BasisJ350P0D1B384.proved) BasisJ350P0D1B416.proved) BasisJ350P0D1B448.proved) BasisJ350P0D1B480.proved) BasisJ350P0D1B512.proved) BasisJ350P0D1B544.proved) BasisJ350P0D1B576.proved) BasisJ350P0D1B608.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1588

namespace Joint104.Literal.AngularCompletion.Entry1588
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(1994104736187100, 5827719779999114)]
def process := scan 0 232 51 points grid350.pick
def shifts := List.range 1
theorem both : degree 0 points = 232 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 232 := both.1
theorem last : terminal angle 232 51 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1588

namespace Joint104.Literal.AngularCompletion.Entry1588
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
end Joint104.Literal.AngularCompletion.Entry1588
namespace Joint104.Literal.AngularCompletion.Entry1588
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries12 bounds12 52 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1588

namespace Joint104.Literal.AngularCompletion.Entry1589
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries12[53]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds12[53]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1589
namespace Joint104.Literal.AngularCompletion.Entry1589
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ350P0D1B0.xs ++ BasisJ350P0D1B32.xs ++ BasisJ350P0D1B64.xs ++ BasisJ350P0D1B96.xs ++ BasisJ350P0D1B128.xs ++ BasisJ350P0D1B160.xs ++ BasisJ350P0D1B192.xs ++ BasisJ350P0D1B224.xs ++ BasisJ350P0D1B256.xs ++ BasisJ350P0D1B288.xs ++ BasisJ350P0D1B320.xs ++ BasisJ350P0D1B352.xs ++ BasisJ350P0D1B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ350P0D1B0.proved BasisJ350P0D1B32.proved) BasisJ350P0D1B64.proved) BasisJ350P0D1B96.proved) BasisJ350P0D1B128.proved) BasisJ350P0D1B160.proved) BasisJ350P0D1B192.proved) BasisJ350P0D1B224.proved) BasisJ350P0D1B256.proved) BasisJ350P0D1B288.proved) BasisJ350P0D1B320.proved) BasisJ350P0D1B352.proved) BasisJ350P0D1B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1589

namespace Joint104.Literal.AngularCompletion.Entry1589
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(28823056589161778, 6411550715163321)]
def process := scan 0 227 55 points grid350.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1589

namespace Joint104.Literal.AngularCompletion.Entry1589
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
end Joint104.Literal.AngularCompletion.Entry1589
namespace Joint104.Literal.AngularCompletion.Entry1589
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries12 bounds12 53 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1589

namespace Joint104.Literal.AngularCompletion.Entry1590
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries12[54]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds12[54]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1590
namespace Joint104.Literal.AngularCompletion.Entry1590
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ350N19D20B0.xs ++ BasisJ350N19D20B32.xs ++ BasisJ350N19D20B64.xs ++ BasisJ350N19D20B96.xs ++ BasisJ350N19D20B128.xs ++ BasisJ350N19D20B160.xs ++ BasisJ350N19D20B192.xs ++ BasisJ350N19D20B224.xs ++ BasisJ350N19D20B256.xs ++ BasisJ350N19D20B288.xs ++ BasisJ350N19D20B320.xs ++ BasisJ350N19D20B352.xs ++ BasisJ350N19D20B384.xs ++ BasisJ350N19D20B416.xs ++ BasisJ350N19D20B448.xs ++ BasisJ350N19D20B480.xs ++ BasisJ350N19D20B512.xs ++ BasisJ350N19D20B544.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ350N19D20B0.proved BasisJ350N19D20B32.proved) BasisJ350N19D20B64.proved) BasisJ350N19D20B96.proved) BasisJ350N19D20B128.proved) BasisJ350N19D20B160.proved) BasisJ350N19D20B192.proved) BasisJ350N19D20B224.proved) BasisJ350N19D20B256.proved) BasisJ350N19D20B288.proved) BasisJ350N19D20B320.proved) BasisJ350N19D20B352.proved) BasisJ350N19D20B384.proved) BasisJ350N19D20B416.proved) BasisJ350N19D20B448.proved) BasisJ350N19D20B480.proved) BasisJ350N19D20B512.proved) BasisJ350N19D20B544.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1590

namespace Joint104.Literal.AngularCompletion.Entry1590
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(120321005750920952, 3528336592038844)]
def process := scan 0 227 57 points grid350.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1590

namespace Joint104.Literal.AngularCompletion.Entry1590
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
end Joint104.Literal.AngularCompletion.Entry1590
namespace Joint104.Literal.AngularCompletion.Entry1590
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries12 bounds12 54 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1590

namespace Joint104.Literal.AngularCompletion.Entry1591
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries12[55]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds12[55]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1591
namespace Joint104.Literal.AngularCompletion.Entry1591
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ350N19D20B0.xs ++ BasisJ350N19D20B32.xs ++ BasisJ350N19D20B64.xs ++ BasisJ350N19D20B96.xs ++ BasisJ350N19D20B128.xs ++ BasisJ350N19D20B160.xs ++ BasisJ350N19D20B192.xs ++ BasisJ350N19D20B224.xs ++ BasisJ350N19D20B256.xs ++ BasisJ350N19D20B288.xs ++ BasisJ350N19D20B320.xs ++ BasisJ350N19D20B352.xs ++ BasisJ350N19D20B384.xs ++ BasisJ350N19D20B416.xs ++ BasisJ350N19D20B448.xs ++ BasisJ350N19D20B480.xs ++ BasisJ350N19D20B512.xs ++ BasisJ350N19D20B544.xs ++ BasisJ350N19D20B576.xs ++ BasisJ350N19D20B608.xs ++ BasisJ350N19D20B640.xs ++ BasisJ350N19D20B672.xs ++ BasisJ350N19D20B704.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ350N19D20B0.proved BasisJ350N19D20B32.proved) BasisJ350N19D20B64.proved) BasisJ350N19D20B96.proved) BasisJ350N19D20B128.proved) BasisJ350N19D20B160.proved) BasisJ350N19D20B192.proved) BasisJ350N19D20B224.proved) BasisJ350N19D20B256.proved) BasisJ350N19D20B288.proved) BasisJ350N19D20B320.proved) BasisJ350N19D20B352.proved) BasisJ350N19D20B384.proved) BasisJ350N19D20B416.proved) BasisJ350N19D20B448.proved) BasisJ350N19D20B480.proved) BasisJ350N19D20B512.proved) BasisJ350N19D20B544.proved) BasisJ350N19D20B576.proved) BasisJ350N19D20B608.proved) BasisJ350N19D20B640.proved) BasisJ350N19D20B672.proved) BasisJ350N19D20B704.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1591

namespace Joint104.Literal.AngularCompletion.Entry1591
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(1100528783464542, 1905702411728464)]
def process := scan 0 235 50 points grid350.pick
def shifts := List.range 1
theorem both : degree 0 points = 235 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 235 := both.1
theorem last : terminal angle 235 50 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1591

namespace Joint104.Literal.AngularCompletion.Entry1591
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
end Joint104.Literal.AngularCompletion.Entry1591
namespace Joint104.Literal.AngularCompletion.Entry1591
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries12 bounds12 55 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1591

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1588 : Run Joint104.Angular.Entries12 Angular.bounds12 52 4 :=
  (chain (chain (one Entry1588.correct) (one Entry1589.correct)) (chain (one Entry1590.correct) (one Entry1591.correct)))
#print axioms run1588
end Joint104.Literal.AngularCompletion
