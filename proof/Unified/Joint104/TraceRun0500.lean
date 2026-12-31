import Unified.Joint104.Knots280
import Unified.Joint104.Ranges03
import Unified.Joint104.ScanBasisJ280N11D20At0
import Unified.Joint104.ScanBasisJ280N19D20At0
import Unified.Joint104.ScanBasisJ280P13D20At0
import Unified.Joint104.ScanBasisJ280P9D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry500
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[116]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[116]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry500
namespace Joint104.Literal.AngularCompletion.Entry500
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280N11D20B0.xs ++ BasisJ280N11D20B32.xs ++ BasisJ280N11D20B64.xs ++ BasisJ280N11D20B96.xs ++ BasisJ280N11D20B128.xs ++ BasisJ280N11D20B160.xs ++ BasisJ280N11D20B192.xs ++ BasisJ280N11D20B224.xs ++ BasisJ280N11D20B256.xs ++ BasisJ280N11D20B288.xs ++ BasisJ280N11D20B320.xs ++ BasisJ280N11D20B352.xs ++ BasisJ280N11D20B384.xs ++ BasisJ280N11D20B416.xs ++ BasisJ280N11D20B448.xs ++ BasisJ280N11D20B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280N11D20B0.proved BasisJ280N11D20B32.proved) BasisJ280N11D20B64.proved) BasisJ280N11D20B96.proved) BasisJ280N11D20B128.proved) BasisJ280N11D20B160.proved) BasisJ280N11D20B192.proved) BasisJ280N11D20B224.proved) BasisJ280N11D20B256.proved) BasisJ280N11D20B288.proved) BasisJ280N11D20B320.proved) BasisJ280N11D20B352.proved) BasisJ280N11D20B384.proved) BasisJ280N11D20B416.proved) BasisJ280N11D20B448.proved) BasisJ280N11D20B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry500

namespace Joint104.Literal.AngularCompletion.Entry500
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(7143475116450003, 2786805013173874)]
def process := scan 0 230 53 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 230 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 230 := both.1
theorem last : terminal angle 230 53 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry500

namespace Joint104.Literal.AngularCompletion.Entry500
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid280.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots280,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid280.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry500
namespace Joint104.Literal.AngularCompletion.Entry500
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 116 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry500

namespace Joint104.Literal.AngularCompletion.Entry501
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[117]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[117]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry501
namespace Joint104.Literal.AngularCompletion.Entry501
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280P13D20B0.xs ++ BasisJ280P13D20B32.xs ++ BasisJ280P13D20B64.xs ++ BasisJ280P13D20B96.xs ++ BasisJ280P13D20B128.xs ++ BasisJ280P13D20B160.xs ++ BasisJ280P13D20B192.xs ++ BasisJ280P13D20B224.xs ++ BasisJ280P13D20B256.xs ++ BasisJ280P13D20B288.xs ++ BasisJ280P13D20B320.xs ++ BasisJ280P13D20B352.xs ++ BasisJ280P13D20B384.xs ++ BasisJ280P13D20B416.xs ++ BasisJ280P13D20B448.xs ++ BasisJ280P13D20B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280P13D20B0.proved BasisJ280P13D20B32.proved) BasisJ280P13D20B64.proved) BasisJ280P13D20B96.proved) BasisJ280P13D20B128.proved) BasisJ280P13D20B160.proved) BasisJ280P13D20B192.proved) BasisJ280P13D20B224.proved) BasisJ280P13D20B256.proved) BasisJ280P13D20B288.proved) BasisJ280P13D20B320.proved) BasisJ280P13D20B352.proved) BasisJ280P13D20B384.proved) BasisJ280P13D20B416.proved) BasisJ280P13D20B448.proved) BasisJ280P13D20B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry501

namespace Joint104.Literal.AngularCompletion.Entry501
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(4272541259129418, 8337893792743682)]
def process := scan 0 230 52 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 230 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 230 := both.1
theorem last : terminal angle 230 52 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry501

namespace Joint104.Literal.AngularCompletion.Entry501
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid280.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots280,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid280.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry501
namespace Joint104.Literal.AngularCompletion.Entry501
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 117 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry501

namespace Joint104.Literal.AngularCompletion.Entry502
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[118]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[118]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry502
namespace Joint104.Literal.AngularCompletion.Entry502
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280P9D1B0.xs ++ BasisJ280P9D1B32.xs ++ BasisJ280P9D1B64.xs ++ BasisJ280P9D1B96.xs ++ BasisJ280P9D1B128.xs ++ BasisJ280P9D1B160.xs ++ BasisJ280P9D1B192.xs ++ BasisJ280P9D1B224.xs ++ BasisJ280P9D1B256.xs ++ BasisJ280P9D1B288.xs ++ BasisJ280P9D1B320.xs ++ BasisJ280P9D1B352.xs ++ BasisJ280P9D1B384.xs ++ BasisJ280P9D1B416.xs ++ BasisJ280P9D1B448.xs ++ BasisJ280P9D1B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280P9D1B0.proved BasisJ280P9D1B32.proved) BasisJ280P9D1B64.proved) BasisJ280P9D1B96.proved) BasisJ280P9D1B128.proved) BasisJ280P9D1B160.proved) BasisJ280P9D1B192.proved) BasisJ280P9D1B224.proved) BasisJ280P9D1B256.proved) BasisJ280P9D1B288.proved) BasisJ280P9D1B320.proved) BasisJ280P9D1B352.proved) BasisJ280P9D1B384.proved) BasisJ280P9D1B416.proved) BasisJ280P9D1B448.proved) BasisJ280P9D1B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry502

namespace Joint104.Literal.AngularCompletion.Entry502
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(3166551803759659, 1062993795031570)]
def process := scan 0 230 52 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 230 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 230 := both.1
theorem last : terminal angle 230 52 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry502

namespace Joint104.Literal.AngularCompletion.Entry502
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid280.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots280,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid280.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry502
namespace Joint104.Literal.AngularCompletion.Entry502
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 118 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry502

namespace Joint104.Literal.AngularCompletion.Entry503
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[119]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[119]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry503
namespace Joint104.Literal.AngularCompletion.Entry503
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280N19D20B0.xs ++ BasisJ280N19D20B32.xs ++ BasisJ280N19D20B64.xs ++ BasisJ280N19D20B96.xs ++ BasisJ280N19D20B128.xs ++ BasisJ280N19D20B160.xs ++ BasisJ280N19D20B192.xs ++ BasisJ280N19D20B224.xs ++ BasisJ280N19D20B256.xs ++ BasisJ280N19D20B288.xs ++ BasisJ280N19D20B320.xs ++ BasisJ280N19D20B352.xs ++ BasisJ280N19D20B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280N19D20B0.proved BasisJ280N19D20B32.proved) BasisJ280N19D20B64.proved) BasisJ280N19D20B96.proved) BasisJ280N19D20B128.proved) BasisJ280N19D20B160.proved) BasisJ280N19D20B192.proved) BasisJ280N19D20B224.proved) BasisJ280N19D20B256.proved) BasisJ280N19D20B288.proved) BasisJ280N19D20B320.proved) BasisJ280N19D20B352.proved) BasisJ280N19D20B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry503

namespace Joint104.Literal.AngularCompletion.Entry503
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(79522104647464511, 102303199665902)]
def process := scan 0 229 57 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry503

namespace Joint104.Literal.AngularCompletion.Entry503
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid280.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots280,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid280.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry503
namespace Joint104.Literal.AngularCompletion.Entry503
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 119 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry503

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run500 : Run Joint104.Angular.Entries03 Angular.bounds03 116 4 :=
  (chain (chain (one Entry500.correct) (one Entry501.correct)) (chain (one Entry502.correct) (one Entry503.correct)))
#print axioms run500
end Joint104.Literal.AngularCompletion
