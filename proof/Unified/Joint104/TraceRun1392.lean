import Unified.Joint104.Knots340
import Unified.Joint104.Ranges10
import Unified.Joint104.ScanBasisJ340N11D20At0
import Unified.Joint104.ScanBasisJ340N19D20At0
import Unified.Joint104.ScanBasisJ340P13D20At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1392
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[112]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[112]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1392
namespace Joint104.Literal.AngularCompletion.Entry1392
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340N19D20B0.xs ++ BasisJ340N19D20B32.xs ++ BasisJ340N19D20B64.xs ++ BasisJ340N19D20B96.xs ++ BasisJ340N19D20B128.xs ++ BasisJ340N19D20B160.xs ++ BasisJ340N19D20B192.xs ++ BasisJ340N19D20B224.xs ++ BasisJ340N19D20B256.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340N19D20B0.proved BasisJ340N19D20B32.proved) BasisJ340N19D20B64.proved) BasisJ340N19D20B96.proved) BasisJ340N19D20B128.proved) BasisJ340N19D20B160.proved) BasisJ340N19D20B192.proved) BasisJ340N19D20B224.proved) BasisJ340N19D20B256.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1392

namespace Joint104.Literal.AngularCompletion.Entry1392
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(143220374950296193, 1682292187117979)]
def process := scan 0 228 57 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1392

namespace Joint104.Literal.AngularCompletion.Entry1392
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid340.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots340,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid340.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1392
namespace Joint104.Literal.AngularCompletion.Entry1392
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 112 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1392

namespace Joint104.Literal.AngularCompletion.Entry1393
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[113]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[113]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1393
namespace Joint104.Literal.AngularCompletion.Entry1393
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340N11D20B0.xs ++ BasisJ340N11D20B32.xs ++ BasisJ340N11D20B64.xs ++ BasisJ340N11D20B96.xs ++ BasisJ340N11D20B128.xs ++ BasisJ340N11D20B160.xs ++ BasisJ340N11D20B192.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340N11D20B0.proved BasisJ340N11D20B32.proved) BasisJ340N11D20B64.proved) BasisJ340N11D20B96.proved) BasisJ340N11D20B128.proved) BasisJ340N11D20B160.proved) BasisJ340N11D20B192.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1393

namespace Joint104.Literal.AngularCompletion.Entry1393
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(104608871751241069, 1867629684094837)]
def process := scan 0 224 57 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 224 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 224 := both.1
theorem last : terminal angle 224 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1393

namespace Joint104.Literal.AngularCompletion.Entry1393
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid340.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots340,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid340.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1393
namespace Joint104.Literal.AngularCompletion.Entry1393
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 113 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1393

namespace Joint104.Literal.AngularCompletion.Entry1394
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[114]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[114]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1394
namespace Joint104.Literal.AngularCompletion.Entry1394
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340N19D20B0.xs ++ BasisJ340N19D20B32.xs ++ BasisJ340N19D20B64.xs ++ BasisJ340N19D20B96.xs ++ BasisJ340N19D20B128.xs ++ BasisJ340N19D20B160.xs ++ BasisJ340N19D20B192.xs ++ BasisJ340N19D20B224.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340N19D20B0.proved BasisJ340N19D20B32.proved) BasisJ340N19D20B64.proved) BasisJ340N19D20B96.proved) BasisJ340N19D20B128.proved) BasisJ340N19D20B160.proved) BasisJ340N19D20B192.proved) BasisJ340N19D20B224.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1394

namespace Joint104.Literal.AngularCompletion.Entry1394
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(143220572358819392, 1660515540052876)]
def process := scan 0 228 57 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1394

namespace Joint104.Literal.AngularCompletion.Entry1394
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid340.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots340,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid340.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1394
namespace Joint104.Literal.AngularCompletion.Entry1394
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 114 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1394

namespace Joint104.Literal.AngularCompletion.Entry1395
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[115]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[115]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1395
namespace Joint104.Literal.AngularCompletion.Entry1395
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340P13D20B0.xs ++ BasisJ340P13D20B32.xs ++ BasisJ340P13D20B64.xs ++ BasisJ340P13D20B96.xs ++ BasisJ340P13D20B128.xs ++ BasisJ340P13D20B160.xs ++ BasisJ340P13D20B192.xs ++ BasisJ340P13D20B224.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340P13D20B0.proved BasisJ340P13D20B32.proved) BasisJ340P13D20B64.proved) BasisJ340P13D20B96.proved) BasisJ340P13D20B128.proved) BasisJ340P13D20B160.proved) BasisJ340P13D20B192.proved) BasisJ340P13D20B224.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1395

namespace Joint104.Literal.AngularCompletion.Entry1395
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(84300068770051852, 962528302868538)]
def process := scan 0 225 57 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1395

namespace Joint104.Literal.AngularCompletion.Entry1395
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid340.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots340,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid340.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1395
namespace Joint104.Literal.AngularCompletion.Entry1395
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 115 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1395

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1392 : Run Joint104.Angular.Entries10 Angular.bounds10 112 4 :=
  (chain (chain (one Entry1392.correct) (one Entry1393.correct)) (chain (one Entry1394.correct) (one Entry1395.correct)))
#print axioms run1392
end Joint104.Literal.AngularCompletion
