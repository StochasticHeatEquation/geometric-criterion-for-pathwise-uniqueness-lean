import Unified.Joint104.Knots280
import Unified.Joint104.Ranges03
import Unified.Joint104.ScanBasisJ280N11D20At0
import Unified.Joint104.ScanBasisJ280N11D20At1
import Unified.Joint104.ScanBasisJ280N19D20At0
import Unified.Joint104.ScanBasisJ280N19D20At1
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry488
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[104]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[104]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry488
namespace Joint104.Literal.AngularCompletion.Entry488
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280N19D20B0.xs ++ BasisJ280N19D20B32.xs ++ BasisJ280N19D20B64.xs ++ BasisJ280N19D20B96.xs ++ BasisJ280N19D20B128.xs ++ BasisJ280N19D20B160.xs ++ BasisJ280N19D20B192.xs ++ BasisJ280N19D20B224.xs ++ BasisJ280N19D20B256.xs ++ BasisJ280N19D20B288.xs ++ BasisJ280N19D20B320.xs ++ BasisJ280N19D20B352.xs ++ BasisJ280N19D20B384.xs ++ BasisJ280N19D20B416.xs ++ BasisJ280N19D20B448.xs ++ BasisJ280N19D20B480.xs ++ BasisJ280N19D20B512.xs ++ BasisJ280N19D20B544.xs ++ BasisJ280N19D20B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280N19D20B0.proved BasisJ280N19D20B32.proved) BasisJ280N19D20B64.proved) BasisJ280N19D20B96.proved) BasisJ280N19D20B128.proved) BasisJ280N19D20B160.proved) BasisJ280N19D20B192.proved) BasisJ280N19D20B224.proved) BasisJ280N19D20B256.proved) BasisJ280N19D20B288.proved) BasisJ280N19D20B320.proved) BasisJ280N19D20B352.proved) BasisJ280N19D20B384.proved) BasisJ280N19D20B416.proved) BasisJ280N19D20B448.proved) BasisJ280N19D20B480.proved) BasisJ280N19D20B512.proved) BasisJ280N19D20B544.proved) BasisJ280N19D20B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry488

namespace Joint104.Literal.AngularCompletion.Entry488
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(4970127687887283, 103425809849798)]
def process := scan 0 233 53 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 233 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 233 := both.1
theorem last : terminal angle 233 53 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry488

namespace Joint104.Literal.AngularCompletion.Entry488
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
end Joint104.Literal.AngularCompletion.Entry488
namespace Joint104.Literal.AngularCompletion.Entry488
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 104 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry488

namespace Joint104.Literal.AngularCompletion.Entry489
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[105]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[105]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry489
namespace Joint104.Literal.AngularCompletion.Entry489
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280N11D20B0.xs ++ BasisJ280N11D20B32.xs ++ BasisJ280N11D20B64.xs ++ BasisJ280N11D20B96.xs ++ BasisJ280N11D20B128.xs ++ BasisJ280N11D20B160.xs ++ BasisJ280N11D20B192.xs ++ BasisJ280N11D20B224.xs ++ BasisJ280N11D20B256.xs ++ BasisJ280N11D20B288.xs ++ BasisJ280N11D20B320.xs ++ BasisJ280N11D20B352.xs ++ BasisJ280N11D20B384.xs ++ BasisJ280N11D20B416.xs ++ BasisJ280N11D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280N11D20B0.proved BasisJ280N11D20B32.proved) BasisJ280N11D20B64.proved) BasisJ280N11D20B96.proved) BasisJ280N11D20B128.proved) BasisJ280N11D20B160.proved) BasisJ280N11D20B192.proved) BasisJ280N11D20B224.proved) BasisJ280N11D20B256.proved) BasisJ280N11D20B288.proved) BasisJ280N11D20B320.proved) BasisJ280N11D20B352.proved) BasisJ280N11D20B384.proved) BasisJ280N11D20B416.proved) BasisJ280N11D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry489

namespace Joint104.Literal.AngularCompletion.Entry489
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(129817146691510874, 4667435740620244)]
def process := scan 0 226 57 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry489

namespace Joint104.Literal.AngularCompletion.Entry489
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
end Joint104.Literal.AngularCompletion.Entry489
namespace Joint104.Literal.AngularCompletion.Entry489
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 105 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry489

namespace Joint104.Literal.AngularCompletion.Entry490
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[106]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[106]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry490
namespace Joint104.Literal.AngularCompletion.Entry490
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280N11D20B0.xs ++ BasisJ280N11D20B32.xs ++ BasisJ280N11D20B64.xs ++ BasisJ280N11D20B96.xs ++ BasisJ280N11D20B128.xs ++ BasisJ280N11D20B160.xs ++ BasisJ280N11D20B192.xs ++ BasisJ280N11D20B224.xs ++ BasisJ280N11D20B256.xs ++ BasisJ280N11D20B288.xs ++ BasisJ280N11D20B320.xs ++ BasisJ280N11D20B352.xs ++ BasisJ280N11D20B384.xs ++ BasisJ280N11D20B416.xs ++ BasisJ280N11D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280N11D20B0.proved BasisJ280N11D20B32.proved) BasisJ280N11D20B64.proved) BasisJ280N11D20B96.proved) BasisJ280N11D20B128.proved) BasisJ280N11D20B160.proved) BasisJ280N11D20B192.proved) BasisJ280N11D20B224.proved) BasisJ280N11D20B256.proved) BasisJ280N11D20B288.proved) BasisJ280N11D20B320.proved) BasisJ280N11D20B352.proved) BasisJ280N11D20B384.proved) BasisJ280N11D20B416.proved) BasisJ280N11D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry490

namespace Joint104.Literal.AngularCompletion.Entry490
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(126808286097455023, 3654714452949905)]
def process := scan 0 226 57 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry490

namespace Joint104.Literal.AngularCompletion.Entry490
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
end Joint104.Literal.AngularCompletion.Entry490
namespace Joint104.Literal.AngularCompletion.Entry490
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 106 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry490

namespace Joint104.Literal.AngularCompletion.Entry491
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[107]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[107]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry491
namespace Joint104.Literal.AngularCompletion.Entry491
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280N11D20B0.xs ++ BasisJ280N11D20B32.xs ++ BasisJ280N11D20B64.xs ++ BasisJ280N11D20B96.xs ++ BasisJ280N11D20B128.xs ++ BasisJ280N11D20B160.xs ++ BasisJ280N11D20B192.xs ++ BasisJ280N11D20B224.xs ++ BasisJ280N11D20B256.xs ++ BasisJ280N11D20B288.xs ++ BasisJ280N11D20B320.xs ++ BasisJ280N11D20B352.xs ++ BasisJ280N11D20B384.xs ++ BasisJ280N11D20B416.xs ++ BasisJ280N11D20B448.xs ++ BasisJ280N11D20B480.xs ++ BasisJ280N11D20B512.xs ++ BasisJ280N11D20B544.xs ++ BasisJ280N11D20B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280N11D20B0.proved BasisJ280N11D20B32.proved) BasisJ280N11D20B64.proved) BasisJ280N11D20B96.proved) BasisJ280N11D20B128.proved) BasisJ280N11D20B160.proved) BasisJ280N11D20B192.proved) BasisJ280N11D20B224.proved) BasisJ280N11D20B256.proved) BasisJ280N11D20B288.proved) BasisJ280N11D20B320.proved) BasisJ280N11D20B352.proved) BasisJ280N11D20B384.proved) BasisJ280N11D20B416.proved) BasisJ280N11D20B448.proved) BasisJ280N11D20B480.proved) BasisJ280N11D20B512.proved) BasisJ280N11D20B544.proved) BasisJ280N11D20B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry491

namespace Joint104.Literal.AngularCompletion.Entry491
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(1042037608076195, 7896413330609227)]
def process := scan 0 233 50 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 233 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 233 := both.1
theorem last : terminal angle 233 50 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry491

namespace Joint104.Literal.AngularCompletion.Entry491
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
end Joint104.Literal.AngularCompletion.Entry491
namespace Joint104.Literal.AngularCompletion.Entry491
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 107 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry491

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run488 : Run Joint104.Angular.Entries03 Angular.bounds03 104 4 :=
  (chain (chain (one Entry488.correct) (one Entry489.correct)) (chain (one Entry490.correct) (one Entry491.correct)))
#print axioms run488
end Joint104.Literal.AngularCompletion
