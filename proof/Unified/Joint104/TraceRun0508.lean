import Unified.Joint104.Knots280
import Unified.Joint104.Ranges03
import Unified.Joint104.ScanBasisJ280N11D20At0
import Unified.Joint104.ScanBasisJ280N19D20At0
import Unified.Joint104.ScanBasisJ280P13D20At0
import Unified.Joint104.ScanBasisJ280P5D2At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry508
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[124]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[124]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry508
namespace Joint104.Literal.AngularCompletion.Entry508
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280N11D20B0.xs ++ BasisJ280N11D20B32.xs ++ BasisJ280N11D20B64.xs ++ BasisJ280N11D20B96.xs ++ BasisJ280N11D20B128.xs ++ BasisJ280N11D20B160.xs ++ BasisJ280N11D20B192.xs ++ BasisJ280N11D20B224.xs ++ BasisJ280N11D20B256.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280N11D20B0.proved BasisJ280N11D20B32.proved) BasisJ280N11D20B64.proved) BasisJ280N11D20B96.proved) BasisJ280N11D20B128.proved) BasisJ280N11D20B160.proved) BasisJ280N11D20B192.proved) BasisJ280N11D20B224.proved) BasisJ280N11D20B256.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry508

namespace Joint104.Literal.AngularCompletion.Entry508
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(134465343549088526, 4789803934227964)]
def process := scan 0 225 57 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry508

namespace Joint104.Literal.AngularCompletion.Entry508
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
end Joint104.Literal.AngularCompletion.Entry508
namespace Joint104.Literal.AngularCompletion.Entry508
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 124 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry508

namespace Joint104.Literal.AngularCompletion.Entry509
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[125]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[125]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry509
namespace Joint104.Literal.AngularCompletion.Entry509
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280P13D20B0.xs ++ BasisJ280P13D20B32.xs ++ BasisJ280P13D20B64.xs ++ BasisJ280P13D20B96.xs ++ BasisJ280P13D20B128.xs ++ BasisJ280P13D20B160.xs ++ BasisJ280P13D20B192.xs ++ BasisJ280P13D20B224.xs ++ BasisJ280P13D20B256.xs ++ BasisJ280P13D20B288.xs ++ BasisJ280P13D20B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280P13D20B0.proved BasisJ280P13D20B32.proved) BasisJ280P13D20B64.proved) BasisJ280P13D20B96.proved) BasisJ280P13D20B128.proved) BasisJ280P13D20B160.proved) BasisJ280P13D20B192.proved) BasisJ280P13D20B224.proved) BasisJ280P13D20B256.proved) BasisJ280P13D20B288.proved) BasisJ280P13D20B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry509

namespace Joint104.Literal.AngularCompletion.Entry509
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(21836779825704420, 1344619401410102)]
def process := scan 0 227 55 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry509

namespace Joint104.Literal.AngularCompletion.Entry509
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
end Joint104.Literal.AngularCompletion.Entry509
namespace Joint104.Literal.AngularCompletion.Entry509
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 125 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry509

namespace Joint104.Literal.AngularCompletion.Entry510
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[126]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[126]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry510
namespace Joint104.Literal.AngularCompletion.Entry510
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280P5D2B0.xs ++ BasisJ280P5D2B32.xs ++ BasisJ280P5D2B64.xs ++ BasisJ280P5D2B96.xs ++ BasisJ280P5D2B128.xs ++ BasisJ280P5D2B160.xs ++ BasisJ280P5D2B192.xs ++ BasisJ280P5D2B224.xs ++ BasisJ280P5D2B256.xs ++ BasisJ280P5D2B288.xs ++ BasisJ280P5D2B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280P5D2B0.proved BasisJ280P5D2B32.proved) BasisJ280P5D2B64.proved) BasisJ280P5D2B96.proved) BasisJ280P5D2B128.proved) BasisJ280P5D2B160.proved) BasisJ280P5D2B192.proved) BasisJ280P5D2B224.proved) BasisJ280P5D2B256.proved) BasisJ280P5D2B288.proved) BasisJ280P5D2B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry510

namespace Joint104.Literal.AngularCompletion.Entry510
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(14806000046014429, 4187983086359591)]
def process := scan 0 227 54 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry510

namespace Joint104.Literal.AngularCompletion.Entry510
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
end Joint104.Literal.AngularCompletion.Entry510
namespace Joint104.Literal.AngularCompletion.Entry510
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 126 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry510

namespace Joint104.Literal.AngularCompletion.Entry511
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[127]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[127]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry511
namespace Joint104.Literal.AngularCompletion.Entry511
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280N19D20B0.xs ++ BasisJ280N19D20B32.xs ++ BasisJ280N19D20B64.xs ++ BasisJ280N19D20B96.xs ++ BasisJ280N19D20B128.xs ++ BasisJ280N19D20B160.xs ++ BasisJ280N19D20B192.xs ++ BasisJ280N19D20B224.xs ++ BasisJ280N19D20B256.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280N19D20B0.proved BasisJ280N19D20B32.proved) BasisJ280N19D20B64.proved) BasisJ280N19D20B96.proved) BasisJ280N19D20B128.proved) BasisJ280N19D20B160.proved) BasisJ280N19D20B192.proved) BasisJ280N19D20B224.proved) BasisJ280N19D20B256.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry511

namespace Joint104.Literal.AngularCompletion.Entry511
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(79522233153185448, 100935094470106)]
def process := scan 0 229 57 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry511

namespace Joint104.Literal.AngularCompletion.Entry511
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
end Joint104.Literal.AngularCompletion.Entry511
namespace Joint104.Literal.AngularCompletion.Entry511
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 127 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry511

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run508 : Run Joint104.Angular.Entries03 Angular.bounds03 124 4 :=
  (chain (chain (one Entry508.correct) (one Entry509.correct)) (chain (one Entry510.correct) (one Entry511.correct)))
#print axioms run508
end Joint104.Literal.AngularCompletion
