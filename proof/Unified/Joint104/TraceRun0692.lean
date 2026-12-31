import Unified.Joint104.Knots295
import Unified.Joint104.Ranges05
import Unified.Joint104.ScanBasisJ295N11D20At0
import Unified.Joint104.ScanBasisJ295N19D20At0
import Unified.Joint104.ScanBasisJ295P13D20At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry692
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[52]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[52]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry692
namespace Joint104.Literal.AngularCompletion.Entry692
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295N11D20B0.xs ++ BasisJ295N11D20B32.xs ++ BasisJ295N11D20B64.xs ++ BasisJ295N11D20B96.xs ++ BasisJ295N11D20B128.xs ++ BasisJ295N11D20B160.xs ++ BasisJ295N11D20B192.xs ++ BasisJ295N11D20B224.xs ++ BasisJ295N11D20B256.xs ++ BasisJ295N11D20B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295N11D20B0.proved BasisJ295N11D20B32.proved) BasisJ295N11D20B64.proved) BasisJ295N11D20B96.proved) BasisJ295N11D20B128.proved) BasisJ295N11D20B160.proved) BasisJ295N11D20B192.proved) BasisJ295N11D20B224.proved) BasisJ295N11D20B256.proved) BasisJ295N11D20B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry692

namespace Joint104.Literal.AngularCompletion.Entry692
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(134620658454334775, 9111356926555396)]
def process := scan 0 224 57 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 224 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 224 := both.1
theorem last : terminal angle 224 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry692

namespace Joint104.Literal.AngularCompletion.Entry692
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid295.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots295,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid295.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry692
namespace Joint104.Literal.AngularCompletion.Entry692
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 52 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry692

namespace Joint104.Literal.AngularCompletion.Entry693
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[53]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[53]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry693
namespace Joint104.Literal.AngularCompletion.Entry693
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295N11D20B0.xs ++ BasisJ295N11D20B32.xs ++ BasisJ295N11D20B64.xs ++ BasisJ295N11D20B96.xs ++ BasisJ295N11D20B128.xs ++ BasisJ295N11D20B160.xs ++ BasisJ295N11D20B192.xs ++ BasisJ295N11D20B224.xs ++ BasisJ295N11D20B256.xs ++ BasisJ295N11D20B288.xs ++ BasisJ295N11D20B320.xs ++ BasisJ295N11D20B352.xs ++ BasisJ295N11D20B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295N11D20B0.proved BasisJ295N11D20B32.proved) BasisJ295N11D20B64.proved) BasisJ295N11D20B96.proved) BasisJ295N11D20B128.proved) BasisJ295N11D20B160.proved) BasisJ295N11D20B192.proved) BasisJ295N11D20B224.proved) BasisJ295N11D20B256.proved) BasisJ295N11D20B288.proved) BasisJ295N11D20B320.proved) BasisJ295N11D20B352.proved) BasisJ295N11D20B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry693

namespace Joint104.Literal.AngularCompletion.Entry693
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(28368187604265118, 2311049180082334)]
def process := scan 0 228 55 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry693

namespace Joint104.Literal.AngularCompletion.Entry693
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid295.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots295,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid295.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry693
namespace Joint104.Literal.AngularCompletion.Entry693
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 53 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry693

namespace Joint104.Literal.AngularCompletion.Entry694
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[54]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[54]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry694
namespace Joint104.Literal.AngularCompletion.Entry694
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295P13D20B0.xs ++ BasisJ295P13D20B32.xs ++ BasisJ295P13D20B64.xs ++ BasisJ295P13D20B96.xs ++ BasisJ295P13D20B128.xs ++ BasisJ295P13D20B160.xs ++ BasisJ295P13D20B192.xs ++ BasisJ295P13D20B224.xs ++ BasisJ295P13D20B256.xs ++ BasisJ295P13D20B288.xs ++ BasisJ295P13D20B320.xs ++ BasisJ295P13D20B352.xs ++ BasisJ295P13D20B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295P13D20B0.proved BasisJ295P13D20B32.proved) BasisJ295P13D20B64.proved) BasisJ295P13D20B96.proved) BasisJ295P13D20B128.proved) BasisJ295P13D20B160.proved) BasisJ295P13D20B192.proved) BasisJ295P13D20B224.proved) BasisJ295P13D20B256.proved) BasisJ295P13D20B288.proved) BasisJ295P13D20B320.proved) BasisJ295P13D20B352.proved) BasisJ295P13D20B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry694

namespace Joint104.Literal.AngularCompletion.Entry694
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(12266588523025496, 2587204393654344)]
def process := scan 0 228 54 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry694

namespace Joint104.Literal.AngularCompletion.Entry694
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid295.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots295,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid295.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry694
namespace Joint104.Literal.AngularCompletion.Entry694
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 54 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry694

namespace Joint104.Literal.AngularCompletion.Entry695
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[55]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[55]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry695
namespace Joint104.Literal.AngularCompletion.Entry695
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295N19D20B0.xs ++ BasisJ295N19D20B32.xs ++ BasisJ295N19D20B64.xs ++ BasisJ295N19D20B96.xs ++ BasisJ295N19D20B128.xs ++ BasisJ295N19D20B160.xs ++ BasisJ295N19D20B192.xs ++ BasisJ295N19D20B224.xs ++ BasisJ295N19D20B256.xs ++ BasisJ295N19D20B288.xs ++ BasisJ295N19D20B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295N19D20B0.proved BasisJ295N19D20B32.proved) BasisJ295N19D20B64.proved) BasisJ295N19D20B96.proved) BasisJ295N19D20B128.proved) BasisJ295N19D20B160.proved) BasisJ295N19D20B192.proved) BasisJ295N19D20B224.proved) BasisJ295N19D20B256.proved) BasisJ295N19D20B288.proved) BasisJ295N19D20B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry695

namespace Joint104.Literal.AngularCompletion.Entry695
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(77395252928026117, 103910591876072)]
def process := scan 0 229 57 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry695

namespace Joint104.Literal.AngularCompletion.Entry695
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid295.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots295,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid295.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry695
namespace Joint104.Literal.AngularCompletion.Entry695
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 55 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry695

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run692 : Run Joint104.Angular.Entries05 Angular.bounds05 52 4 :=
  (chain (chain (one Entry692.correct) (one Entry693.correct)) (chain (one Entry694.correct) (one Entry695.correct)))
#print axioms run692
end Joint104.Literal.AngularCompletion
