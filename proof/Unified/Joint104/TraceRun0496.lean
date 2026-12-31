import Unified.Joint104.Knots280
import Unified.Joint104.Ranges03
import Unified.Joint104.ScanBasisJ280N11D20At0
import Unified.Joint104.ScanBasisJ280N19D20At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry496
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[112]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[112]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry496
namespace Joint104.Literal.AngularCompletion.Entry496
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280N19D20B0.xs ++ BasisJ280N19D20B32.xs ++ BasisJ280N19D20B64.xs ++ BasisJ280N19D20B96.xs ++ BasisJ280N19D20B128.xs ++ BasisJ280N19D20B160.xs ++ BasisJ280N19D20B192.xs ++ BasisJ280N19D20B224.xs ++ BasisJ280N19D20B256.xs ++ BasisJ280N19D20B288.xs ++ BasisJ280N19D20B320.xs ++ BasisJ280N19D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280N19D20B0.proved BasisJ280N19D20B32.proved) BasisJ280N19D20B64.proved) BasisJ280N19D20B96.proved) BasisJ280N19D20B128.proved) BasisJ280N19D20B160.proved) BasisJ280N19D20B192.proved) BasisJ280N19D20B224.proved) BasisJ280N19D20B256.proved) BasisJ280N19D20B288.proved) BasisJ280N19D20B320.proved) BasisJ280N19D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry496

namespace Joint104.Literal.AngularCompletion.Entry496
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(74843540100704832, 93310919530684)]
def process := scan 0 227 57 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry496

namespace Joint104.Literal.AngularCompletion.Entry496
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
end Joint104.Literal.AngularCompletion.Entry496
namespace Joint104.Literal.AngularCompletion.Entry496
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 112 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry496

namespace Joint104.Literal.AngularCompletion.Entry497
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[113]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[113]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry497
namespace Joint104.Literal.AngularCompletion.Entry497
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280N19D20B0.xs ++ BasisJ280N19D20B32.xs ++ BasisJ280N19D20B64.xs ++ BasisJ280N19D20B96.xs ++ BasisJ280N19D20B128.xs ++ BasisJ280N19D20B160.xs ++ BasisJ280N19D20B192.xs ++ BasisJ280N19D20B224.xs ++ BasisJ280N19D20B256.xs ++ BasisJ280N19D20B288.xs ++ BasisJ280N19D20B320.xs ++ BasisJ280N19D20B352.xs ++ BasisJ280N19D20B384.xs ++ BasisJ280N19D20B416.xs ++ BasisJ280N19D20B448.xs ++ BasisJ280N19D20B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280N19D20B0.proved BasisJ280N19D20B32.proved) BasisJ280N19D20B64.proved) BasisJ280N19D20B96.proved) BasisJ280N19D20B128.proved) BasisJ280N19D20B160.proved) BasisJ280N19D20B192.proved) BasisJ280N19D20B224.proved) BasisJ280N19D20B256.proved) BasisJ280N19D20B288.proved) BasisJ280N19D20B320.proved) BasisJ280N19D20B352.proved) BasisJ280N19D20B384.proved) BasisJ280N19D20B416.proved) BasisJ280N19D20B448.proved) BasisJ280N19D20B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry497

namespace Joint104.Literal.AngularCompletion.Entry497
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(39761034114536760, 102745777490038)]
def process := scan 0 230 56 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 230 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 230 := both.1
theorem last : terminal angle 230 56 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry497

namespace Joint104.Literal.AngularCompletion.Entry497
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
end Joint104.Literal.AngularCompletion.Entry497
namespace Joint104.Literal.AngularCompletion.Entry497
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 113 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry497

namespace Joint104.Literal.AngularCompletion.Entry498
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[114]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[114]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry498
namespace Joint104.Literal.AngularCompletion.Entry498
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280N11D20B0.xs ++ BasisJ280N11D20B32.xs ++ BasisJ280N11D20B64.xs ++ BasisJ280N11D20B96.xs ++ BasisJ280N11D20B128.xs ++ BasisJ280N11D20B160.xs ++ BasisJ280N11D20B192.xs ++ BasisJ280N11D20B224.xs ++ BasisJ280N11D20B256.xs ++ BasisJ280N11D20B288.xs ++ BasisJ280N11D20B320.xs ++ BasisJ280N11D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280N11D20B0.proved BasisJ280N11D20B32.proved) BasisJ280N11D20B64.proved) BasisJ280N11D20B96.proved) BasisJ280N11D20B128.proved) BasisJ280N11D20B160.proved) BasisJ280N11D20B192.proved) BasisJ280N11D20B224.proved) BasisJ280N11D20B256.proved) BasisJ280N11D20B288.proved) BasisJ280N11D20B320.proved) BasisJ280N11D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry498

namespace Joint104.Literal.AngularCompletion.Entry498
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(134465088331499183, 11980203382799268)]
def process := scan 0 225 57 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry498

namespace Joint104.Literal.AngularCompletion.Entry498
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
end Joint104.Literal.AngularCompletion.Entry498
namespace Joint104.Literal.AngularCompletion.Entry498
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 114 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry498

namespace Joint104.Literal.AngularCompletion.Entry499
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[115]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[115]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry499
namespace Joint104.Literal.AngularCompletion.Entry499
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280N11D20B0.xs ++ BasisJ280N11D20B32.xs ++ BasisJ280N11D20B64.xs ++ BasisJ280N11D20B96.xs ++ BasisJ280N11D20B128.xs ++ BasisJ280N11D20B160.xs ++ BasisJ280N11D20B192.xs ++ BasisJ280N11D20B224.xs ++ BasisJ280N11D20B256.xs ++ BasisJ280N11D20B288.xs ++ BasisJ280N11D20B320.xs ++ BasisJ280N11D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280N11D20B0.proved BasisJ280N11D20B32.proved) BasisJ280N11D20B64.proved) BasisJ280N11D20B96.proved) BasisJ280N11D20B128.proved) BasisJ280N11D20B160.proved) BasisJ280N11D20B192.proved) BasisJ280N11D20B224.proved) BasisJ280N11D20B256.proved) BasisJ280N11D20B288.proved) BasisJ280N11D20B320.proved) BasisJ280N11D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry499

namespace Joint104.Literal.AngularCompletion.Entry499
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(115469026010539983, 3087801150558810)]
def process := scan 0 225 57 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry499

namespace Joint104.Literal.AngularCompletion.Entry499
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
end Joint104.Literal.AngularCompletion.Entry499
namespace Joint104.Literal.AngularCompletion.Entry499
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 115 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry499

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run496 : Run Joint104.Angular.Entries03 Angular.bounds03 112 4 :=
  (chain (chain (one Entry496.correct) (one Entry497.correct)) (chain (one Entry498.correct) (one Entry499.correct)))
#print axioms run496
end Joint104.Literal.AngularCompletion
