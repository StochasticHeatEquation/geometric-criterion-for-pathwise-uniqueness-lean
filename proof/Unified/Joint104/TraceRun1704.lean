import Unified.Joint104.Knots372
import Unified.Joint104.Ranges13
import Unified.Joint104.ScanBasisJ372N11D20At0
import Unified.Joint104.ScanBasisJ372N19D20At0
import Unified.Joint104.ScanBasisJ372P13D20At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1704
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries13[40]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds13[40]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1704
namespace Joint104.Literal.AngularCompletion.Entry1704
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ372N19D20B0.xs ++ BasisJ372N19D20B32.xs ++ BasisJ372N19D20B64.xs ++ BasisJ372N19D20B96.xs ++ BasisJ372N19D20B128.xs ++ BasisJ372N19D20B160.xs ++ BasisJ372N19D20B192.xs ++ BasisJ372N19D20B224.xs ++ BasisJ372N19D20B256.xs ++ BasisJ372N19D20B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ372N19D20B0.proved BasisJ372N19D20B32.proved) BasisJ372N19D20B64.proved) BasisJ372N19D20B96.proved) BasisJ372N19D20B128.proved) BasisJ372N19D20B160.proved) BasisJ372N19D20B192.proved) BasisJ372N19D20B224.proved) BasisJ372N19D20B256.proved) BasisJ372N19D20B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1704

namespace Joint104.Literal.AngularCompletion.Entry1704
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(79966477841737157, 217161610596414)]
def process := scan 0 228 57 points grid372.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1704

namespace Joint104.Literal.AngularCompletion.Entry1704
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
end Joint104.Literal.AngularCompletion.Entry1704
namespace Joint104.Literal.AngularCompletion.Entry1704
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries13 bounds13 40 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1704

namespace Joint104.Literal.AngularCompletion.Entry1705
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries13[41]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds13[41]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1705
namespace Joint104.Literal.AngularCompletion.Entry1705
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ372N11D20B0.xs ++ BasisJ372N11D20B32.xs ++ BasisJ372N11D20B64.xs ++ BasisJ372N11D20B96.xs ++ BasisJ372N11D20B128.xs ++ BasisJ372N11D20B160.xs ++ BasisJ372N11D20B192.xs ++ BasisJ372N11D20B224.xs ++ BasisJ372N11D20B256.xs ++ BasisJ372N11D20B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ372N11D20B0.proved BasisJ372N11D20B32.proved) BasisJ372N11D20B64.proved) BasisJ372N11D20B96.proved) BasisJ372N11D20B128.proved) BasisJ372N11D20B160.proved) BasisJ372N11D20B192.proved) BasisJ372N11D20B224.proved) BasisJ372N11D20B256.proved) BasisJ372N11D20B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1705

namespace Joint104.Literal.AngularCompletion.Entry1705
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(128956384537714842, 5869331841833569)]
def process := scan 0 225 57 points grid372.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1705

namespace Joint104.Literal.AngularCompletion.Entry1705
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
end Joint104.Literal.AngularCompletion.Entry1705
namespace Joint104.Literal.AngularCompletion.Entry1705
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries13 bounds13 41 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1705

namespace Joint104.Literal.AngularCompletion.Entry1706
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries13[42]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds13[42]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1706
namespace Joint104.Literal.AngularCompletion.Entry1706
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ372N11D20B0.xs ++ BasisJ372N11D20B32.xs ++ BasisJ372N11D20B64.xs ++ BasisJ372N11D20B96.xs ++ BasisJ372N11D20B128.xs ++ BasisJ372N11D20B160.xs ++ BasisJ372N11D20B192.xs ++ BasisJ372N11D20B224.xs ++ BasisJ372N11D20B256.xs ++ BasisJ372N11D20B288.xs ++ BasisJ372N11D20B320.xs ++ BasisJ372N11D20B352.xs ++ BasisJ372N11D20B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ372N11D20B0.proved BasisJ372N11D20B32.proved) BasisJ372N11D20B64.proved) BasisJ372N11D20B96.proved) BasisJ372N11D20B128.proved) BasisJ372N11D20B160.proved) BasisJ372N11D20B192.proved) BasisJ372N11D20B224.proved) BasisJ372N11D20B256.proved) BasisJ372N11D20B288.proved) BasisJ372N11D20B320.proved) BasisJ372N11D20B352.proved) BasisJ372N11D20B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1706

namespace Joint104.Literal.AngularCompletion.Entry1706
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(54806578622790745, 2544708570365734)]
def process := scan 0 227 56 points grid372.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 56 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1706

namespace Joint104.Literal.AngularCompletion.Entry1706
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
end Joint104.Literal.AngularCompletion.Entry1706
namespace Joint104.Literal.AngularCompletion.Entry1706
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries13 bounds13 42 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1706

namespace Joint104.Literal.AngularCompletion.Entry1707
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries13[43]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds13[43]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1707
namespace Joint104.Literal.AngularCompletion.Entry1707
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ372P13D20B0.xs ++ BasisJ372P13D20B32.xs ++ BasisJ372P13D20B64.xs ++ BasisJ372P13D20B96.xs ++ BasisJ372P13D20B128.xs ++ BasisJ372P13D20B160.xs ++ BasisJ372P13D20B192.xs ++ BasisJ372P13D20B224.xs ++ BasisJ372P13D20B256.xs ++ BasisJ372P13D20B288.xs ++ BasisJ372P13D20B320.xs ++ BasisJ372P13D20B352.xs ++ BasisJ372P13D20B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ372P13D20B0.proved BasisJ372P13D20B32.proved) BasisJ372P13D20B64.proved) BasisJ372P13D20B96.proved) BasisJ372P13D20B128.proved) BasisJ372P13D20B160.proved) BasisJ372P13D20B192.proved) BasisJ372P13D20B224.proved) BasisJ372P13D20B256.proved) BasisJ372P13D20B288.proved) BasisJ372P13D20B320.proved) BasisJ372P13D20B352.proved) BasisJ372P13D20B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1707

namespace Joint104.Literal.AngularCompletion.Entry1707
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(22627612507872021, 2923815679502458)]
def process := scan 0 227 55 points grid372.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1707

namespace Joint104.Literal.AngularCompletion.Entry1707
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
end Joint104.Literal.AngularCompletion.Entry1707
namespace Joint104.Literal.AngularCompletion.Entry1707
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries13 bounds13 43 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1707

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1704 : Run Joint104.Angular.Entries13 Angular.bounds13 40 4 :=
  (chain (chain (one Entry1704.correct) (one Entry1705.correct)) (chain (one Entry1706.correct) (one Entry1707.correct)))
#print axioms run1704
end Joint104.Literal.AngularCompletion
