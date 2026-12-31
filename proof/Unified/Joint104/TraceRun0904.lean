import Unified.Joint104.Knots315
import Unified.Joint104.Ranges07
import Unified.Joint104.ScanBasisJ315N11D20At0
import Unified.Joint104.ScanBasisJ315N19D20At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry904
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries07[8]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds07[8]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry904
namespace Joint104.Literal.AngularCompletion.Entry904
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315N19D20B0.xs ++ BasisJ315N19D20B32.xs ++ BasisJ315N19D20B64.xs ++ BasisJ315N19D20B96.xs ++ BasisJ315N19D20B128.xs ++ BasisJ315N19D20B160.xs ++ BasisJ315N19D20B192.xs ++ BasisJ315N19D20B224.xs ++ BasisJ315N19D20B256.xs ++ BasisJ315N19D20B288.xs ++ BasisJ315N19D20B320.xs ++ BasisJ315N19D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315N19D20B0.proved BasisJ315N19D20B32.proved) BasisJ315N19D20B64.proved) BasisJ315N19D20B96.proved) BasisJ315N19D20B128.proved) BasisJ315N19D20B160.proved) BasisJ315N19D20B192.proved) BasisJ315N19D20B224.proved) BasisJ315N19D20B256.proved) BasisJ315N19D20B288.proved) BasisJ315N19D20B320.proved) BasisJ315N19D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry904

namespace Joint104.Literal.AngularCompletion.Entry904
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(87904933244068629, 218846590765807)]
def process := scan 0 228 57 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry904

namespace Joint104.Literal.AngularCompletion.Entry904
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid315.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots315,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid315.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry904
namespace Joint104.Literal.AngularCompletion.Entry904
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries07 bounds07 8 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry904

namespace Joint104.Literal.AngularCompletion.Entry905
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries07[9]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds07[9]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry905
namespace Joint104.Literal.AngularCompletion.Entry905
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315N19D20B0.xs ++ BasisJ315N19D20B32.xs ++ BasisJ315N19D20B64.xs ++ BasisJ315N19D20B96.xs ++ BasisJ315N19D20B128.xs ++ BasisJ315N19D20B160.xs ++ BasisJ315N19D20B192.xs ++ BasisJ315N19D20B224.xs ++ BasisJ315N19D20B256.xs ++ BasisJ315N19D20B288.xs ++ BasisJ315N19D20B320.xs ++ BasisJ315N19D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315N19D20B0.proved BasisJ315N19D20B32.proved) BasisJ315N19D20B64.proved) BasisJ315N19D20B96.proved) BasisJ315N19D20B128.proved) BasisJ315N19D20B160.proved) BasisJ315N19D20B192.proved) BasisJ315N19D20B224.proved) BasisJ315N19D20B256.proved) BasisJ315N19D20B288.proved) BasisJ315N19D20B320.proved) BasisJ315N19D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry905

namespace Joint104.Literal.AngularCompletion.Entry905
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(140646801968980737, 1869449759308288)]
def process := scan 0 226 57 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry905

namespace Joint104.Literal.AngularCompletion.Entry905
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid315.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots315,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid315.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry905
namespace Joint104.Literal.AngularCompletion.Entry905
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries07 bounds07 9 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry905

namespace Joint104.Literal.AngularCompletion.Entry906
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries07[10]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds07[10]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry906
namespace Joint104.Literal.AngularCompletion.Entry906
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315N19D20B0.xs ++ BasisJ315N19D20B32.xs ++ BasisJ315N19D20B64.xs ++ BasisJ315N19D20B96.xs ++ BasisJ315N19D20B128.xs ++ BasisJ315N19D20B160.xs ++ BasisJ315N19D20B192.xs ++ BasisJ315N19D20B224.xs ++ BasisJ315N19D20B256.xs ++ BasisJ315N19D20B288.xs ++ BasisJ315N19D20B320.xs ++ BasisJ315N19D20B352.xs ++ BasisJ315N19D20B384.xs ++ BasisJ315N19D20B416.xs ++ BasisJ315N19D20B448.xs ++ BasisJ315N19D20B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315N19D20B0.proved BasisJ315N19D20B32.proved) BasisJ315N19D20B64.proved) BasisJ315N19D20B96.proved) BasisJ315N19D20B128.proved) BasisJ315N19D20B160.proved) BasisJ315N19D20B192.proved) BasisJ315N19D20B224.proved) BasisJ315N19D20B256.proved) BasisJ315N19D20B288.proved) BasisJ315N19D20B320.proved) BasisJ315N19D20B352.proved) BasisJ315N19D20B384.proved) BasisJ315N19D20B416.proved) BasisJ315N19D20B448.proved) BasisJ315N19D20B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry906

namespace Joint104.Literal.AngularCompletion.Entry906
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(37359687314862792, 108125417506345)]
def process := scan 0 230 56 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 230 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 230 := both.1
theorem last : terminal angle 230 56 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry906

namespace Joint104.Literal.AngularCompletion.Entry906
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid315.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots315,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid315.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry906
namespace Joint104.Literal.AngularCompletion.Entry906
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries07 bounds07 10 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry906

namespace Joint104.Literal.AngularCompletion.Entry907
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries07[11]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds07[11]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry907
namespace Joint104.Literal.AngularCompletion.Entry907
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315N11D20B0.xs ++ BasisJ315N11D20B32.xs ++ BasisJ315N11D20B64.xs ++ BasisJ315N11D20B96.xs ++ BasisJ315N11D20B128.xs ++ BasisJ315N11D20B160.xs ++ BasisJ315N11D20B192.xs ++ BasisJ315N11D20B224.xs ++ BasisJ315N11D20B256.xs ++ BasisJ315N11D20B288.xs ++ BasisJ315N11D20B320.xs ++ BasisJ315N11D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315N11D20B0.proved BasisJ315N11D20B32.proved) BasisJ315N11D20B64.proved) BasisJ315N11D20B96.proved) BasisJ315N11D20B128.proved) BasisJ315N11D20B160.proved) BasisJ315N11D20B192.proved) BasisJ315N11D20B224.proved) BasisJ315N11D20B256.proved) BasisJ315N11D20B288.proved) BasisJ315N11D20B320.proved) BasisJ315N11D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry907

namespace Joint104.Literal.AngularCompletion.Entry907
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(103612307694334154, 2472572181006656)]
def process := scan 0 225 57 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry907

namespace Joint104.Literal.AngularCompletion.Entry907
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid315.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots315,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid315.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry907
namespace Joint104.Literal.AngularCompletion.Entry907
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries07 bounds07 11 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry907

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run904 : Run Joint104.Angular.Entries07 Angular.bounds07 8 4 :=
  (chain (chain (one Entry904.correct) (one Entry905.correct)) (chain (one Entry906.correct) (one Entry907.correct)))
#print axioms run904
end Joint104.Literal.AngularCompletion
