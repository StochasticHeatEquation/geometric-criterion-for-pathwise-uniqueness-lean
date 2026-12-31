import Unified.Joint104.Knots295
import Unified.Joint104.Ranges05
import Unified.Joint104.ScanBasisJ295N11D20At0
import Unified.Joint104.ScanBasisJ295N19D20At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry684
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[44]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[44]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry684
namespace Joint104.Literal.AngularCompletion.Entry684
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295N19D20B0.xs ++ BasisJ295N19D20B32.xs ++ BasisJ295N19D20B64.xs ++ BasisJ295N19D20B96.xs ++ BasisJ295N19D20B128.xs ++ BasisJ295N19D20B160.xs ++ BasisJ295N19D20B192.xs ++ BasisJ295N19D20B224.xs ++ BasisJ295N19D20B256.xs ++ BasisJ295N19D20B288.xs ++ BasisJ295N19D20B320.xs ++ BasisJ295N19D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295N19D20B0.proved BasisJ295N19D20B32.proved) BasisJ295N19D20B64.proved) BasisJ295N19D20B96.proved) BasisJ295N19D20B128.proved) BasisJ295N19D20B160.proved) BasisJ295N19D20B192.proved) BasisJ295N19D20B224.proved) BasisJ295N19D20B256.proved) BasisJ295N19D20B288.proved) BasisJ295N19D20B320.proved) BasisJ295N19D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry684

namespace Joint104.Literal.AngularCompletion.Entry684
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(91052915806086125, 219641035699658)]
def process := scan 0 228 57 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry684

namespace Joint104.Literal.AngularCompletion.Entry684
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
end Joint104.Literal.AngularCompletion.Entry684
namespace Joint104.Literal.AngularCompletion.Entry684
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 44 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry684

namespace Joint104.Literal.AngularCompletion.Entry685
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[45]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[45]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry685
namespace Joint104.Literal.AngularCompletion.Entry685
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295N19D20B0.xs ++ BasisJ295N19D20B32.xs ++ BasisJ295N19D20B64.xs ++ BasisJ295N19D20B96.xs ++ BasisJ295N19D20B128.xs ++ BasisJ295N19D20B160.xs ++ BasisJ295N19D20B192.xs ++ BasisJ295N19D20B224.xs ++ BasisJ295N19D20B256.xs ++ BasisJ295N19D20B288.xs ++ BasisJ295N19D20B320.xs ++ BasisJ295N19D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295N19D20B0.proved BasisJ295N19D20B32.proved) BasisJ295N19D20B64.proved) BasisJ295N19D20B96.proved) BasisJ295N19D20B128.proved) BasisJ295N19D20B160.proved) BasisJ295N19D20B192.proved) BasisJ295N19D20B224.proved) BasisJ295N19D20B256.proved) BasisJ295N19D20B288.proved) BasisJ295N19D20B320.proved) BasisJ295N19D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry685

namespace Joint104.Literal.AngularCompletion.Entry685
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(72841769116570379, 97644967990718)]
def process := scan 0 227 57 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry685

namespace Joint104.Literal.AngularCompletion.Entry685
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
end Joint104.Literal.AngularCompletion.Entry685
namespace Joint104.Literal.AngularCompletion.Entry685
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 45 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry685

namespace Joint104.Literal.AngularCompletion.Entry686
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[46]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[46]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry686
namespace Joint104.Literal.AngularCompletion.Entry686
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295N19D20B0.xs ++ BasisJ295N19D20B32.xs ++ BasisJ295N19D20B64.xs ++ BasisJ295N19D20B96.xs ++ BasisJ295N19D20B128.xs ++ BasisJ295N19D20B160.xs ++ BasisJ295N19D20B192.xs ++ BasisJ295N19D20B224.xs ++ BasisJ295N19D20B256.xs ++ BasisJ295N19D20B288.xs ++ BasisJ295N19D20B320.xs ++ BasisJ295N19D20B352.xs ++ BasisJ295N19D20B384.xs ++ BasisJ295N19D20B416.xs ++ BasisJ295N19D20B448.xs ++ BasisJ295N19D20B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295N19D20B0.proved BasisJ295N19D20B32.proved) BasisJ295N19D20B64.proved) BasisJ295N19D20B96.proved) BasisJ295N19D20B128.proved) BasisJ295N19D20B160.proved) BasisJ295N19D20B192.proved) BasisJ295N19D20B224.proved) BasisJ295N19D20B256.proved) BasisJ295N19D20B288.proved) BasisJ295N19D20B320.proved) BasisJ295N19D20B352.proved) BasisJ295N19D20B384.proved) BasisJ295N19D20B416.proved) BasisJ295N19D20B448.proved) BasisJ295N19D20B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry686

namespace Joint104.Literal.AngularCompletion.Entry686
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(38697583154723527, 105029969258484)]
def process := scan 0 230 56 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 230 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 230 := both.1
theorem last : terminal angle 230 56 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry686

namespace Joint104.Literal.AngularCompletion.Entry686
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
end Joint104.Literal.AngularCompletion.Entry686
namespace Joint104.Literal.AngularCompletion.Entry686
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 46 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry686

namespace Joint104.Literal.AngularCompletion.Entry687
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[47]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[47]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry687
namespace Joint104.Literal.AngularCompletion.Entry687
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295N11D20B0.xs ++ BasisJ295N11D20B32.xs ++ BasisJ295N11D20B64.xs ++ BasisJ295N11D20B96.xs ++ BasisJ295N11D20B128.xs ++ BasisJ295N11D20B160.xs ++ BasisJ295N11D20B192.xs ++ BasisJ295N11D20B224.xs ++ BasisJ295N11D20B256.xs ++ BasisJ295N11D20B288.xs ++ BasisJ295N11D20B320.xs ++ BasisJ295N11D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295N11D20B0.proved BasisJ295N11D20B32.proved) BasisJ295N11D20B64.proved) BasisJ295N11D20B96.proved) BasisJ295N11D20B128.proved) BasisJ295N11D20B160.proved) BasisJ295N11D20B192.proved) BasisJ295N11D20B224.proved) BasisJ295N11D20B256.proved) BasisJ295N11D20B288.proved) BasisJ295N11D20B320.proved) BasisJ295N11D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry687

namespace Joint104.Literal.AngularCompletion.Entry687
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(133496969162611666, 11095027990678165)]
def process := scan 0 225 57 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry687

namespace Joint104.Literal.AngularCompletion.Entry687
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
end Joint104.Literal.AngularCompletion.Entry687
namespace Joint104.Literal.AngularCompletion.Entry687
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 47 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry687

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run684 : Run Joint104.Angular.Entries05 Angular.bounds05 44 4 :=
  (chain (chain (one Entry684.correct) (one Entry685.correct)) (chain (one Entry686.correct) (one Entry687.correct)))
#print axioms run684
end Joint104.Literal.AngularCompletion
