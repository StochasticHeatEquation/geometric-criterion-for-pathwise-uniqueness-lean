import Unified.Joint104.Knots295
import Unified.Joint104.Ranges05
import Unified.Joint104.ScanBasisJ295N19D20At0
import Unified.Joint104.ScanBasisJ295P13D20At0
import Unified.Joint104.ScanBasisJ295P9D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry700
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[60]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[60]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry700
namespace Joint104.Literal.AngularCompletion.Entry700
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295P9D1B0.xs ++ BasisJ295P9D1B32.xs ++ BasisJ295P9D1B64.xs ++ BasisJ295P9D1B96.xs ++ BasisJ295P9D1B128.xs ++ BasisJ295P9D1B160.xs ++ BasisJ295P9D1B192.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295P9D1B0.proved BasisJ295P9D1B32.proved) BasisJ295P9D1B64.proved) BasisJ295P9D1B96.proved) BasisJ295P9D1B128.proved) BasisJ295P9D1B160.proved) BasisJ295P9D1B192.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry700

namespace Joint104.Literal.AngularCompletion.Entry700
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(52199340229862239, 1765500609204464)]
def process := scan 0 222 56 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 222 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 222 := both.1
theorem last : terminal angle 222 56 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry700

namespace Joint104.Literal.AngularCompletion.Entry700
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
end Joint104.Literal.AngularCompletion.Entry700
namespace Joint104.Literal.AngularCompletion.Entry700
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 60 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry700

namespace Joint104.Literal.AngularCompletion.Entry701
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[61]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[61]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry701
namespace Joint104.Literal.AngularCompletion.Entry701
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295N19D20B0.xs ++ BasisJ295N19D20B32.xs ++ BasisJ295N19D20B64.xs ++ BasisJ295N19D20B96.xs ++ BasisJ295N19D20B128.xs ++ BasisJ295N19D20B160.xs ++ BasisJ295N19D20B192.xs ++ BasisJ295N19D20B224.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295N19D20B0.proved BasisJ295N19D20B32.proved) BasisJ295N19D20B64.proved) BasisJ295N19D20B96.proved) BasisJ295N19D20B128.proved) BasisJ295N19D20B160.proved) BasisJ295N19D20B192.proved) BasisJ295N19D20B224.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry701

namespace Joint104.Literal.AngularCompletion.Entry701
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(77395433504803388, 101901671824918)]
def process := scan 0 229 57 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry701

namespace Joint104.Literal.AngularCompletion.Entry701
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
end Joint104.Literal.AngularCompletion.Entry701
namespace Joint104.Literal.AngularCompletion.Entry701
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 61 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry701

namespace Joint104.Literal.AngularCompletion.Entry702
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[62]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[62]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry702
namespace Joint104.Literal.AngularCompletion.Entry702
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295P13D20B0.xs ++ BasisJ295P13D20B32.xs ++ BasisJ295P13D20B64.xs ++ BasisJ295P13D20B96.xs ++ BasisJ295P13D20B128.xs ++ BasisJ295P13D20B160.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295P13D20B0.proved BasisJ295P13D20B32.proved) BasisJ295P13D20B64.proved) BasisJ295P13D20B96.proved) BasisJ295P13D20B128.proved) BasisJ295P13D20B160.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry702

namespace Joint104.Literal.AngularCompletion.Entry702
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(78317523508226677, 438893881960948)]
def process := scan 0 223 57 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 223 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 223 := both.1
theorem last : terminal angle 223 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry702

namespace Joint104.Literal.AngularCompletion.Entry702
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
end Joint104.Literal.AngularCompletion.Entry702
namespace Joint104.Literal.AngularCompletion.Entry702
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 62 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry702

namespace Joint104.Literal.AngularCompletion.Entry703
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[63]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[63]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry703
namespace Joint104.Literal.AngularCompletion.Entry703
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295P13D20B0.xs ++ BasisJ295P13D20B32.xs ++ BasisJ295P13D20B64.xs ++ BasisJ295P13D20B96.xs ++ BasisJ295P13D20B128.xs ++ BasisJ295P13D20B160.xs ++ BasisJ295P13D20B192.xs ++ BasisJ295P13D20B224.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295P13D20B0.proved BasisJ295P13D20B32.proved) BasisJ295P13D20B64.proved) BasisJ295P13D20B96.proved) BasisJ295P13D20B128.proved) BasisJ295P13D20B160.proved) BasisJ295P13D20B192.proved) BasisJ295P13D20B224.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry703

namespace Joint104.Literal.AngularCompletion.Entry703
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(83212372495154760, 725013859363584)]
def process := scan 0 225 57 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry703

namespace Joint104.Literal.AngularCompletion.Entry703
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
end Joint104.Literal.AngularCompletion.Entry703
namespace Joint104.Literal.AngularCompletion.Entry703
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 63 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry703

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run700 : Run Joint104.Angular.Entries05 Angular.bounds05 60 4 :=
  (chain (chain (one Entry700.correct) (one Entry701.correct)) (chain (one Entry702.correct) (one Entry703.correct)))
#print axioms run700
end Joint104.Literal.AngularCompletion
