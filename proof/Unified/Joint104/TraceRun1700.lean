import Unified.Joint104.Knots372
import Unified.Joint104.Ranges13
import Unified.Joint104.ScanBasisJ372N11D20At0
import Unified.Joint104.ScanBasisJ372N19D20At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1700
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries13[36]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds13[36]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1700
namespace Joint104.Literal.AngularCompletion.Entry1700
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ372N19D20B0.xs ++ BasisJ372N19D20B32.xs ++ BasisJ372N19D20B64.xs ++ BasisJ372N19D20B96.xs ++ BasisJ372N19D20B128.xs ++ BasisJ372N19D20B160.xs ++ BasisJ372N19D20B192.xs ++ BasisJ372N19D20B224.xs ++ BasisJ372N19D20B256.xs ++ BasisJ372N19D20B288.xs ++ BasisJ372N19D20B320.xs ++ BasisJ372N19D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ372N19D20B0.proved BasisJ372N19D20B32.proved) BasisJ372N19D20B64.proved) BasisJ372N19D20B96.proved) BasisJ372N19D20B128.proved) BasisJ372N19D20B160.proved) BasisJ372N19D20B192.proved) BasisJ372N19D20B224.proved) BasisJ372N19D20B256.proved) BasisJ372N19D20B288.proved) BasisJ372N19D20B320.proved) BasisJ372N19D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1700

namespace Joint104.Literal.AngularCompletion.Entry1700
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(79966415594496574, 220720971472828)]
def process := scan 0 228 57 points grid372.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1700

namespace Joint104.Literal.AngularCompletion.Entry1700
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
end Joint104.Literal.AngularCompletion.Entry1700
namespace Joint104.Literal.AngularCompletion.Entry1700
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries13 bounds13 36 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1700

namespace Joint104.Literal.AngularCompletion.Entry1701
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries13[37]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds13[37]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1701
namespace Joint104.Literal.AngularCompletion.Entry1701
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ372N19D20B0.xs ++ BasisJ372N19D20B32.xs ++ BasisJ372N19D20B64.xs ++ BasisJ372N19D20B96.xs ++ BasisJ372N19D20B128.xs ++ BasisJ372N19D20B160.xs ++ BasisJ372N19D20B192.xs ++ BasisJ372N19D20B224.xs ++ BasisJ372N19D20B256.xs ++ BasisJ372N19D20B288.xs ++ BasisJ372N19D20B320.xs ++ BasisJ372N19D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ372N19D20B0.proved BasisJ372N19D20B32.proved) BasisJ372N19D20B64.proved) BasisJ372N19D20B96.proved) BasisJ372N19D20B128.proved) BasisJ372N19D20B160.proved) BasisJ372N19D20B192.proved) BasisJ372N19D20B224.proved) BasisJ372N19D20B256.proved) BasisJ372N19D20B288.proved) BasisJ372N19D20B320.proved) BasisJ372N19D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1701

namespace Joint104.Literal.AngularCompletion.Entry1701
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(127945264728734240, 1556356012685888)]
def process := scan 0 226 57 points grid372.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1701

namespace Joint104.Literal.AngularCompletion.Entry1701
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
end Joint104.Literal.AngularCompletion.Entry1701
namespace Joint104.Literal.AngularCompletion.Entry1701
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries13 bounds13 37 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1701

namespace Joint104.Literal.AngularCompletion.Entry1702
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries13[38]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds13[38]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1702
namespace Joint104.Literal.AngularCompletion.Entry1702
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ372N19D20B0.xs ++ BasisJ372N19D20B32.xs ++ BasisJ372N19D20B64.xs ++ BasisJ372N19D20B96.xs ++ BasisJ372N19D20B128.xs ++ BasisJ372N19D20B160.xs ++ BasisJ372N19D20B192.xs ++ BasisJ372N19D20B224.xs ++ BasisJ372N19D20B256.xs ++ BasisJ372N19D20B288.xs ++ BasisJ372N19D20B320.xs ++ BasisJ372N19D20B352.xs ++ BasisJ372N19D20B384.xs ++ BasisJ372N19D20B416.xs ++ BasisJ372N19D20B448.xs ++ BasisJ372N19D20B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ372N19D20B0.proved BasisJ372N19D20B32.proved) BasisJ372N19D20B64.proved) BasisJ372N19D20B96.proved) BasisJ372N19D20B128.proved) BasisJ372N19D20B160.proved) BasisJ372N19D20B192.proved) BasisJ372N19D20B224.proved) BasisJ372N19D20B256.proved) BasisJ372N19D20B288.proved) BasisJ372N19D20B320.proved) BasisJ372N19D20B352.proved) BasisJ372N19D20B384.proved) BasisJ372N19D20B416.proved) BasisJ372N19D20B448.proved) BasisJ372N19D20B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1702

namespace Joint104.Literal.AngularCompletion.Entry1702
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(67971618232053488, 1510504527321184)]
def process := scan 0 229 56 points grid372.pick
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 56 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1702

namespace Joint104.Literal.AngularCompletion.Entry1702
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
end Joint104.Literal.AngularCompletion.Entry1702
namespace Joint104.Literal.AngularCompletion.Entry1702
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries13 bounds13 38 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1702

namespace Joint104.Literal.AngularCompletion.Entry1703
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries13[39]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds13[39]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1703
namespace Joint104.Literal.AngularCompletion.Entry1703
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ372N11D20B0.xs ++ BasisJ372N11D20B32.xs ++ BasisJ372N11D20B64.xs ++ BasisJ372N11D20B96.xs ++ BasisJ372N11D20B128.xs ++ BasisJ372N11D20B160.xs ++ BasisJ372N11D20B192.xs ++ BasisJ372N11D20B224.xs ++ BasisJ372N11D20B256.xs ++ BasisJ372N11D20B288.xs ++ BasisJ372N11D20B320.xs ++ BasisJ372N11D20B352.xs ++ BasisJ372N11D20B384.xs ++ BasisJ372N11D20B416.xs ++ BasisJ372N11D20B448.xs ++ BasisJ372N11D20B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ372N11D20B0.proved BasisJ372N11D20B32.proved) BasisJ372N11D20B64.proved) BasisJ372N11D20B96.proved) BasisJ372N11D20B128.proved) BasisJ372N11D20B160.proved) BasisJ372N11D20B192.proved) BasisJ372N11D20B224.proved) BasisJ372N11D20B256.proved) BasisJ372N11D20B288.proved) BasisJ372N11D20B320.proved) BasisJ372N11D20B352.proved) BasisJ372N11D20B384.proved) BasisJ372N11D20B416.proved) BasisJ372N11D20B448.proved) BasisJ372N11D20B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1703

namespace Joint104.Literal.AngularCompletion.Entry1703
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(13701638396083097, 2964197240763076)]
def process := scan 0 229 54 points grid372.pick
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1703

namespace Joint104.Literal.AngularCompletion.Entry1703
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
end Joint104.Literal.AngularCompletion.Entry1703
namespace Joint104.Literal.AngularCompletion.Entry1703
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries13 bounds13 39 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1703

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1700 : Run Joint104.Angular.Entries13 Angular.bounds13 36 4 :=
  (chain (chain (one Entry1700.correct) (one Entry1701.correct)) (chain (one Entry1702.correct) (one Entry1703.correct)))
#print axioms run1700
end Joint104.Literal.AngularCompletion
