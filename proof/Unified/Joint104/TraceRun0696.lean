import Unified.Joint104.Knots295
import Unified.Joint104.Ranges05
import Unified.Joint104.ScanBasisJ295N11D20At0
import Unified.Joint104.ScanBasisJ295N19D20At0
import Unified.Joint104.ScanBasisJ295P5D2At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry696
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[56]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[56]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry696
namespace Joint104.Literal.AngularCompletion.Entry696
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295N11D20B0.xs ++ BasisJ295N11D20B32.xs ++ BasisJ295N11D20B64.xs ++ BasisJ295N11D20B96.xs ++ BasisJ295N11D20B128.xs ++ BasisJ295N11D20B160.xs ++ BasisJ295N11D20B192.xs ++ BasisJ295N11D20B224.xs ++ BasisJ295N11D20B256.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295N11D20B0.proved BasisJ295N11D20B32.proved) BasisJ295N11D20B64.proved) BasisJ295N11D20B96.proved) BasisJ295N11D20B128.proved) BasisJ295N11D20B160.proved) BasisJ295N11D20B192.proved) BasisJ295N11D20B224.proved) BasisJ295N11D20B256.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry696

namespace Joint104.Literal.AngularCompletion.Entry696
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(133497222542723285, 4760295626225377)]
def process := scan 0 225 57 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry696

namespace Joint104.Literal.AngularCompletion.Entry696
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
end Joint104.Literal.AngularCompletion.Entry696
namespace Joint104.Literal.AngularCompletion.Entry696
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 56 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry696

namespace Joint104.Literal.AngularCompletion.Entry697
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[57]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[57]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry697
namespace Joint104.Literal.AngularCompletion.Entry697
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295N11D20B0.xs ++ BasisJ295N11D20B32.xs ++ BasisJ295N11D20B64.xs ++ BasisJ295N11D20B96.xs ++ BasisJ295N11D20B128.xs ++ BasisJ295N11D20B160.xs ++ BasisJ295N11D20B192.xs ++ BasisJ295N11D20B224.xs ++ BasisJ295N11D20B256.xs ++ BasisJ295N11D20B288.xs ++ BasisJ295N11D20B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295N11D20B0.proved BasisJ295N11D20B32.proved) BasisJ295N11D20B64.proved) BasisJ295N11D20B96.proved) BasisJ295N11D20B128.proved) BasisJ295N11D20B160.proved) BasisJ295N11D20B192.proved) BasisJ295N11D20B224.proved) BasisJ295N11D20B256.proved) BasisJ295N11D20B288.proved) BasisJ295N11D20B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry697

namespace Joint104.Literal.AngularCompletion.Entry697
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(56736412633485805, 2048168985582854)]
def process := scan 0 227 56 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 56 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry697

namespace Joint104.Literal.AngularCompletion.Entry697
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
end Joint104.Literal.AngularCompletion.Entry697
namespace Joint104.Literal.AngularCompletion.Entry697
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 57 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry697

namespace Joint104.Literal.AngularCompletion.Entry698
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[58]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[58]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry698
namespace Joint104.Literal.AngularCompletion.Entry698
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295N19D20B0.xs ++ BasisJ295N19D20B32.xs ++ BasisJ295N19D20B64.xs ++ BasisJ295N19D20B96.xs ++ BasisJ295N19D20B128.xs ++ BasisJ295N19D20B160.xs ++ BasisJ295N19D20B192.xs ++ BasisJ295N19D20B224.xs ++ BasisJ295N19D20B256.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295N19D20B0.proved BasisJ295N19D20B32.proved) BasisJ295N19D20B64.proved) BasisJ295N19D20B96.proved) BasisJ295N19D20B128.proved) BasisJ295N19D20B160.proved) BasisJ295N19D20B192.proved) BasisJ295N19D20B224.proved) BasisJ295N19D20B256.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry698

namespace Joint104.Literal.AngularCompletion.Entry698
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(77395326817982628, 103058663192214)]
def process := scan 0 229 57 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry698

namespace Joint104.Literal.AngularCompletion.Entry698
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
end Joint104.Literal.AngularCompletion.Entry698
namespace Joint104.Literal.AngularCompletion.Entry698
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 58 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry698

namespace Joint104.Literal.AngularCompletion.Entry699
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[59]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[59]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry699
namespace Joint104.Literal.AngularCompletion.Entry699
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295P5D2B0.xs ++ BasisJ295P5D2B32.xs ++ BasisJ295P5D2B64.xs ++ BasisJ295P5D2B96.xs ++ BasisJ295P5D2B128.xs ++ BasisJ295P5D2B160.xs ++ BasisJ295P5D2B192.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295P5D2B0.proved BasisJ295P5D2B32.proved) BasisJ295P5D2B64.proved) BasisJ295P5D2B96.proved) BasisJ295P5D2B128.proved) BasisJ295P5D2B160.proved) BasisJ295P5D2B192.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry699

namespace Joint104.Literal.AngularCompletion.Entry699
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(108236083959408531, 2277358167112964)]
def process := scan 0 222 57 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 222 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 222 := both.1
theorem last : terminal angle 222 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry699

namespace Joint104.Literal.AngularCompletion.Entry699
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
end Joint104.Literal.AngularCompletion.Entry699
namespace Joint104.Literal.AngularCompletion.Entry699
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 59 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry699

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run696 : Run Joint104.Angular.Entries05 Angular.bounds05 56 4 :=
  (chain (chain (one Entry696.correct) (one Entry697.correct)) (chain (one Entry698.correct) (one Entry699.correct)))
#print axioms run696
end Joint104.Literal.AngularCompletion
