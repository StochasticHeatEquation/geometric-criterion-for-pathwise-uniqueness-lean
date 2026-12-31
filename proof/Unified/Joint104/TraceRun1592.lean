import Unified.Joint104.Knots350
import Unified.Joint104.Ranges12
import Unified.Joint104.ScanBasisJ350N11D20At0
import Unified.Joint104.ScanBasisJ350N11D20At1
import Unified.Joint104.ScanBasisJ350N19D20At0
import Unified.Joint104.ScanBasisJ350N19D20At1
import Unified.Joint104.ScanBasisJ350P13D20At0
import Unified.Joint104.ScanBasisJ350P13D20At1
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1592
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries12[56]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds12[56]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1592
namespace Joint104.Literal.AngularCompletion.Entry1592
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ350N11D20B0.xs ++ BasisJ350N11D20B32.xs ++ BasisJ350N11D20B64.xs ++ BasisJ350N11D20B96.xs ++ BasisJ350N11D20B128.xs ++ BasisJ350N11D20B160.xs ++ BasisJ350N11D20B192.xs ++ BasisJ350N11D20B224.xs ++ BasisJ350N11D20B256.xs ++ BasisJ350N11D20B288.xs ++ BasisJ350N11D20B320.xs ++ BasisJ350N11D20B352.xs ++ BasisJ350N11D20B384.xs ++ BasisJ350N11D20B416.xs ++ BasisJ350N11D20B448.xs ++ BasisJ350N11D20B480.xs ++ BasisJ350N11D20B512.xs ++ BasisJ350N11D20B544.xs ++ BasisJ350N11D20B576.xs ++ BasisJ350N11D20B608.xs ++ BasisJ350N11D20B640.xs ++ BasisJ350N11D20B672.xs ++ BasisJ350N11D20B704.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ350N11D20B0.proved BasisJ350N11D20B32.proved) BasisJ350N11D20B64.proved) BasisJ350N11D20B96.proved) BasisJ350N11D20B128.proved) BasisJ350N11D20B160.proved) BasisJ350N11D20B192.proved) BasisJ350N11D20B224.proved) BasisJ350N11D20B256.proved) BasisJ350N11D20B288.proved) BasisJ350N11D20B320.proved) BasisJ350N11D20B352.proved) BasisJ350N11D20B384.proved) BasisJ350N11D20B416.proved) BasisJ350N11D20B448.proved) BasisJ350N11D20B480.proved) BasisJ350N11D20B512.proved) BasisJ350N11D20B544.proved) BasisJ350N11D20B576.proved) BasisJ350N11D20B608.proved) BasisJ350N11D20B640.proved) BasisJ350N11D20B672.proved) BasisJ350N11D20B704.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1592

namespace Joint104.Literal.AngularCompletion.Entry1592
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(472301957318797, 3784526699595206)]
def process := scan 0 235 49 points grid350.pick
def shifts := List.range 1
theorem both : degree 0 points = 235 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 235 := both.1
theorem last : terminal angle 235 49 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1592

namespace Joint104.Literal.AngularCompletion.Entry1592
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
end Joint104.Literal.AngularCompletion.Entry1592
namespace Joint104.Literal.AngularCompletion.Entry1592
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries12 bounds12 56 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1592

namespace Joint104.Literal.AngularCompletion.Entry1593
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries12[57]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds12[57]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1593
namespace Joint104.Literal.AngularCompletion.Entry1593
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ350P13D20B0.xs ++ BasisJ350P13D20B32.xs ++ BasisJ350P13D20B64.xs ++ BasisJ350P13D20B96.xs ++ BasisJ350P13D20B128.xs ++ BasisJ350P13D20B160.xs ++ BasisJ350P13D20B192.xs ++ BasisJ350P13D20B224.xs ++ BasisJ350P13D20B256.xs ++ BasisJ350P13D20B288.xs ++ BasisJ350P13D20B320.xs ++ BasisJ350P13D20B352.xs ++ BasisJ350P13D20B384.xs ++ BasisJ350P13D20B416.xs ++ BasisJ350P13D20B448.xs ++ BasisJ350P13D20B480.xs ++ BasisJ350P13D20B512.xs ++ BasisJ350P13D20B544.xs ++ BasisJ350P13D20B576.xs ++ BasisJ350P13D20B608.xs ++ BasisJ350P13D20B640.xs ++ BasisJ350P13D20B672.xs ++ BasisJ350P13D20B704.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ350P13D20B0.proved BasisJ350P13D20B32.proved) BasisJ350P13D20B64.proved) BasisJ350P13D20B96.proved) BasisJ350P13D20B128.proved) BasisJ350P13D20B160.proved) BasisJ350P13D20B192.proved) BasisJ350P13D20B224.proved) BasisJ350P13D20B256.proved) BasisJ350P13D20B288.proved) BasisJ350P13D20B320.proved) BasisJ350P13D20B352.proved) BasisJ350P13D20B384.proved) BasisJ350P13D20B416.proved) BasisJ350P13D20B448.proved) BasisJ350P13D20B480.proved) BasisJ350P13D20B512.proved) BasisJ350P13D20B544.proved) BasisJ350P13D20B576.proved) BasisJ350P13D20B608.proved) BasisJ350P13D20B640.proved) BasisJ350P13D20B672.proved) BasisJ350P13D20B704.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1593

namespace Joint104.Literal.AngularCompletion.Entry1593
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(471920098389391, 3533259752655761)]
def process := scan 0 235 49 points grid350.pick
def shifts := List.range 1
theorem both : degree 0 points = 235 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 235 := both.1
theorem last : terminal angle 235 49 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1593

namespace Joint104.Literal.AngularCompletion.Entry1593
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
end Joint104.Literal.AngularCompletion.Entry1593
namespace Joint104.Literal.AngularCompletion.Entry1593
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries12 bounds12 57 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1593

namespace Joint104.Literal.AngularCompletion.Entry1594
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries12[58]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds12[58]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1594
namespace Joint104.Literal.AngularCompletion.Entry1594
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ350N19D20B0.xs ++ BasisJ350N19D20B32.xs ++ BasisJ350N19D20B64.xs ++ BasisJ350N19D20B96.xs ++ BasisJ350N19D20B128.xs ++ BasisJ350N19D20B160.xs ++ BasisJ350N19D20B192.xs ++ BasisJ350N19D20B224.xs ++ BasisJ350N19D20B256.xs ++ BasisJ350N19D20B288.xs ++ BasisJ350N19D20B320.xs ++ BasisJ350N19D20B352.xs ++ BasisJ350N19D20B384.xs ++ BasisJ350N19D20B416.xs ++ BasisJ350N19D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ350N19D20B0.proved BasisJ350N19D20B32.proved) BasisJ350N19D20B64.proved) BasisJ350N19D20B96.proved) BasisJ350N19D20B128.proved) BasisJ350N19D20B160.proved) BasisJ350N19D20B192.proved) BasisJ350N19D20B224.proved) BasisJ350N19D20B256.proved) BasisJ350N19D20B288.proved) BasisJ350N19D20B320.proved) BasisJ350N19D20B352.proved) BasisJ350N19D20B384.proved) BasisJ350N19D20B416.proved) BasisJ350N19D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1594

namespace Joint104.Literal.AngularCompletion.Entry1594
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(132579887041155658, 2950043157295644)]
def process := scan 0 226 57 points grid350.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1594

namespace Joint104.Literal.AngularCompletion.Entry1594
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
end Joint104.Literal.AngularCompletion.Entry1594
namespace Joint104.Literal.AngularCompletion.Entry1594
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries12 bounds12 58 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1594

namespace Joint104.Literal.AngularCompletion.Entry1595
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries12[59]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds12[59]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1595
namespace Joint104.Literal.AngularCompletion.Entry1595
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ350N19D20B0.xs ++ BasisJ350N19D20B32.xs ++ BasisJ350N19D20B64.xs ++ BasisJ350N19D20B96.xs ++ BasisJ350N19D20B128.xs ++ BasisJ350N19D20B160.xs ++ BasisJ350N19D20B192.xs ++ BasisJ350N19D20B224.xs ++ BasisJ350N19D20B256.xs ++ BasisJ350N19D20B288.xs ++ BasisJ350N19D20B320.xs ++ BasisJ350N19D20B352.xs ++ BasisJ350N19D20B384.xs ++ BasisJ350N19D20B416.xs ++ BasisJ350N19D20B448.xs ++ BasisJ350N19D20B480.xs ++ BasisJ350N19D20B512.xs ++ BasisJ350N19D20B544.xs ++ BasisJ350N19D20B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ350N19D20B0.proved BasisJ350N19D20B32.proved) BasisJ350N19D20B64.proved) BasisJ350N19D20B96.proved) BasisJ350N19D20B128.proved) BasisJ350N19D20B160.proved) BasisJ350N19D20B192.proved) BasisJ350N19D20B224.proved) BasisJ350N19D20B256.proved) BasisJ350N19D20B288.proved) BasisJ350N19D20B320.proved) BasisJ350N19D20B352.proved) BasisJ350N19D20B384.proved) BasisJ350N19D20B416.proved) BasisJ350N19D20B448.proved) BasisJ350N19D20B480.proved) BasisJ350N19D20B512.proved) BasisJ350N19D20B544.proved) BasisJ350N19D20B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1595

namespace Joint104.Literal.AngularCompletion.Entry1595
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(17608464403107818, 1661817148992464)]
def process := scan 0 231 54 points grid350.pick
def shifts := List.range 1
theorem both : degree 0 points = 231 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 231 := both.1
theorem last : terminal angle 231 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1595

namespace Joint104.Literal.AngularCompletion.Entry1595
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
end Joint104.Literal.AngularCompletion.Entry1595
namespace Joint104.Literal.AngularCompletion.Entry1595
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries12 bounds12 59 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1595

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1592 : Run Joint104.Angular.Entries12 Angular.bounds12 56 4 :=
  (chain (chain (one Entry1592.correct) (one Entry1593.correct)) (chain (one Entry1594.correct) (one Entry1595.correct)))
#print axioms run1592
end Joint104.Literal.AngularCompletion
