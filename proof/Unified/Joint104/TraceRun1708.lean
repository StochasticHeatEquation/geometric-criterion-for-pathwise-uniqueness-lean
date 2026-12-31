import Unified.Joint104.Knots372
import Unified.Joint104.Ranges13
import Unified.Joint104.ScanBasisJ372N11D20At0
import Unified.Joint104.ScanBasisJ372P13D20At0
import Unified.Joint104.ScanBasisJ372P5D2At0
import Unified.Joint104.ScanBasisJ372P9D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1708
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries13[44]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds13[44]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1708
namespace Joint104.Literal.AngularCompletion.Entry1708
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ372N11D20B0.xs ++ BasisJ372N11D20B32.xs ++ BasisJ372N11D20B64.xs ++ BasisJ372N11D20B96.xs ++ BasisJ372N11D20B128.xs ++ BasisJ372N11D20B160.xs ++ BasisJ372N11D20B192.xs ++ BasisJ372N11D20B224.xs ++ BasisJ372N11D20B256.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ372N11D20B0.proved BasisJ372N11D20B32.proved) BasisJ372N11D20B64.proved) BasisJ372N11D20B96.proved) BasisJ372N11D20B128.proved) BasisJ372N11D20B160.proved) BasisJ372N11D20B192.proved) BasisJ372N11D20B224.proved) BasisJ372N11D20B256.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1708

namespace Joint104.Literal.AngularCompletion.Entry1708
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(128956529145828512, 4655248500900204)]
def process := scan 0 225 57 points grid372.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1708

namespace Joint104.Literal.AngularCompletion.Entry1708
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid372.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots372,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid372.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1708
namespace Joint104.Literal.AngularCompletion.Entry1708
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries13 bounds13 44 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1708

namespace Joint104.Literal.AngularCompletion.Entry1709
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries13[45]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds13[45]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1709
namespace Joint104.Literal.AngularCompletion.Entry1709
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ372P9D1B0.xs ++ BasisJ372P9D1B32.xs ++ BasisJ372P9D1B64.xs ++ BasisJ372P9D1B96.xs ++ BasisJ372P9D1B128.xs ++ BasisJ372P9D1B160.xs ++ BasisJ372P9D1B192.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ372P9D1B0.proved BasisJ372P9D1B32.proved) BasisJ372P9D1B64.proved) BasisJ372P9D1B96.proved) BasisJ372P9D1B128.proved) BasisJ372P9D1B160.proved) BasisJ372P9D1B192.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1709

namespace Joint104.Literal.AngularCompletion.Entry1709
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(108321869550026371, 2927477334181789)]
def process := scan 0 221 57 points grid372.pick
def shifts := List.range 1
theorem both : degree 0 points = 221 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 221 := both.1
theorem last : terminal angle 221 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1709

namespace Joint104.Literal.AngularCompletion.Entry1709
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid372.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots372,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid372.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1709
namespace Joint104.Literal.AngularCompletion.Entry1709
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries13 bounds13 45 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1709

namespace Joint104.Literal.AngularCompletion.Entry1710
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries13[46]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds13[46]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1710
namespace Joint104.Literal.AngularCompletion.Entry1710
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ372P13D20B0.xs ++ BasisJ372P13D20B32.xs ++ BasisJ372P13D20B64.xs ++ BasisJ372P13D20B96.xs ++ BasisJ372P13D20B128.xs ++ BasisJ372P13D20B160.xs ++ BasisJ372P13D20B192.xs ++ BasisJ372P13D20B224.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ372P13D20B0.proved BasisJ372P13D20B32.proved) BasisJ372P13D20B64.proved) BasisJ372P13D20B96.proved) BasisJ372P13D20B128.proved) BasisJ372P13D20B160.proved) BasisJ372P13D20B192.proved) BasisJ372P13D20B224.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1710

namespace Joint104.Literal.AngularCompletion.Entry1710
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(85038095166754097, 1129492865980012)]
def process := scan 0 225 57 points grid372.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1710

namespace Joint104.Literal.AngularCompletion.Entry1710
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid372.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots372,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid372.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1710
namespace Joint104.Literal.AngularCompletion.Entry1710
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries13 bounds13 46 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1710

namespace Joint104.Literal.AngularCompletion.Entry1711
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries13[47]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds13[47]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1711
namespace Joint104.Literal.AngularCompletion.Entry1711
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ372P5D2B0.xs ++ BasisJ372P5D2B32.xs ++ BasisJ372P5D2B64.xs ++ BasisJ372P5D2B96.xs ++ BasisJ372P5D2B128.xs ++ BasisJ372P5D2B160.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ372P5D2B0.proved BasisJ372P5D2B32.proved) BasisJ372P5D2B64.proved) BasisJ372P5D2B96.proved) BasisJ372P5D2B128.proved) BasisJ372P5D2B160.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1711

namespace Joint104.Literal.AngularCompletion.Entry1711
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(115661483243496927, 3755372083268360)]
def process := scan 0 223 57 points grid372.pick
def shifts := List.range 1
theorem both : degree 0 points = 223 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 223 := both.1
theorem last : terminal angle 223 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1711

namespace Joint104.Literal.AngularCompletion.Entry1711
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid372.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots372,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid372.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1711
namespace Joint104.Literal.AngularCompletion.Entry1711
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries13 bounds13 47 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1711

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1708 : Run Joint104.Angular.Entries13 Angular.bounds13 44 4 :=
  (chain (chain (one Entry1708.correct) (one Entry1709.correct)) (chain (one Entry1710.correct) (one Entry1711.correct)))
#print axioms run1708
end Joint104.Literal.AngularCompletion
