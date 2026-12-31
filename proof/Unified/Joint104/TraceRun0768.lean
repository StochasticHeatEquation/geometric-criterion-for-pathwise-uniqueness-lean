import Unified.Joint104.Knots295
import Unified.Joint104.Ranges06
import Unified.Joint104.ScanBasisJ295P0D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry768
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries06[0]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds06[0]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry768
namespace Joint104.Literal.AngularCompletion.Entry768
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295P0D1B0.xs ++ BasisJ295P0D1B32.xs ++ BasisJ295P0D1B64.xs ++ BasisJ295P0D1B96.xs ++ BasisJ295P0D1B128.xs ++ BasisJ295P0D1B160.xs ++ BasisJ295P0D1B192.xs ++ BasisJ295P0D1B224.xs ++ BasisJ295P0D1B256.xs ++ BasisJ295P0D1B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295P0D1B0.proved BasisJ295P0D1B32.proved) BasisJ295P0D1B64.proved) BasisJ295P0D1B96.proved) BasisJ295P0D1B128.proved) BasisJ295P0D1B160.proved) BasisJ295P0D1B192.proved) BasisJ295P0D1B224.proved) BasisJ295P0D1B256.proved) BasisJ295P0D1B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry768

namespace Joint104.Literal.AngularCompletion.Entry768
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(77169376147943295, 929060613220465)]
def process := scan 0 225 57 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry768

namespace Joint104.Literal.AngularCompletion.Entry768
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
end Joint104.Literal.AngularCompletion.Entry768
namespace Joint104.Literal.AngularCompletion.Entry768
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries06 bounds06 0 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry768

namespace Joint104.Literal.AngularCompletion.Entry769
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries06[1]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds06[1]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry769
namespace Joint104.Literal.AngularCompletion.Entry769
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295P0D1B0.xs ++ BasisJ295P0D1B32.xs ++ BasisJ295P0D1B64.xs ++ BasisJ295P0D1B96.xs ++ BasisJ295P0D1B128.xs ++ BasisJ295P0D1B160.xs ++ BasisJ295P0D1B192.xs ++ BasisJ295P0D1B224.xs ++ BasisJ295P0D1B256.xs ++ BasisJ295P0D1B288.xs ++ BasisJ295P0D1B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295P0D1B0.proved BasisJ295P0D1B32.proved) BasisJ295P0D1B64.proved) BasisJ295P0D1B96.proved) BasisJ295P0D1B128.proved) BasisJ295P0D1B160.proved) BasisJ295P0D1B192.proved) BasisJ295P0D1B224.proved) BasisJ295P0D1B256.proved) BasisJ295P0D1B288.proved) BasisJ295P0D1B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry769

namespace Joint104.Literal.AngularCompletion.Entry769
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(85400853899083515, 1400914015231719)]
def process := scan 0 225 57 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry769

namespace Joint104.Literal.AngularCompletion.Entry769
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
end Joint104.Literal.AngularCompletion.Entry769
namespace Joint104.Literal.AngularCompletion.Entry769
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries06 bounds06 1 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry769

namespace Joint104.Literal.AngularCompletion.Entry770
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries06[2]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds06[2]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry770
namespace Joint104.Literal.AngularCompletion.Entry770
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295P0D1B0.xs ++ BasisJ295P0D1B32.xs ++ BasisJ295P0D1B64.xs ++ BasisJ295P0D1B96.xs ++ BasisJ295P0D1B128.xs ++ BasisJ295P0D1B160.xs ++ BasisJ295P0D1B192.xs ++ BasisJ295P0D1B224.xs ++ BasisJ295P0D1B256.xs ++ BasisJ295P0D1B288.xs ++ BasisJ295P0D1B320.xs ++ BasisJ295P0D1B352.xs ++ BasisJ295P0D1B384.xs ++ BasisJ295P0D1B416.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295P0D1B0.proved BasisJ295P0D1B32.proved) BasisJ295P0D1B64.proved) BasisJ295P0D1B96.proved) BasisJ295P0D1B128.proved) BasisJ295P0D1B160.proved) BasisJ295P0D1B192.proved) BasisJ295P0D1B224.proved) BasisJ295P0D1B256.proved) BasisJ295P0D1B288.proved) BasisJ295P0D1B320.proved) BasisJ295P0D1B352.proved) BasisJ295P0D1B384.proved) BasisJ295P0D1B416.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry770

namespace Joint104.Literal.AngularCompletion.Entry770
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(108891533773552836, 2218171883950320)]
def process := scan 0 226 57 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry770

namespace Joint104.Literal.AngularCompletion.Entry770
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
end Joint104.Literal.AngularCompletion.Entry770
namespace Joint104.Literal.AngularCompletion.Entry770
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries06 bounds06 2 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry770

namespace Joint104.Literal.AngularCompletion.Entry771
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries06[3]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds06[3]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry771
namespace Joint104.Literal.AngularCompletion.Entry771
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295P0D1B0.xs ++ BasisJ295P0D1B32.xs ++ BasisJ295P0D1B64.xs ++ BasisJ295P0D1B96.xs ++ BasisJ295P0D1B128.xs ++ BasisJ295P0D1B160.xs ++ BasisJ295P0D1B192.xs ++ BasisJ295P0D1B224.xs ++ BasisJ295P0D1B256.xs ++ BasisJ295P0D1B288.xs ++ BasisJ295P0D1B320.xs ++ BasisJ295P0D1B352.xs ++ BasisJ295P0D1B384.xs ++ BasisJ295P0D1B416.xs ++ BasisJ295P0D1B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295P0D1B0.proved BasisJ295P0D1B32.proved) BasisJ295P0D1B64.proved) BasisJ295P0D1B96.proved) BasisJ295P0D1B128.proved) BasisJ295P0D1B160.proved) BasisJ295P0D1B192.proved) BasisJ295P0D1B224.proved) BasisJ295P0D1B256.proved) BasisJ295P0D1B288.proved) BasisJ295P0D1B320.proved) BasisJ295P0D1B352.proved) BasisJ295P0D1B384.proved) BasisJ295P0D1B416.proved) BasisJ295P0D1B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry771

namespace Joint104.Literal.AngularCompletion.Entry771
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(126300911629508216, 4023362087121612)]
def process := scan 0 226 57 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry771

namespace Joint104.Literal.AngularCompletion.Entry771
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
end Joint104.Literal.AngularCompletion.Entry771
namespace Joint104.Literal.AngularCompletion.Entry771
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries06 bounds06 3 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry771

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run768 : Run Joint104.Angular.Entries06 Angular.bounds06 0 4 :=
  (chain (chain (one Entry768.correct) (one Entry769.correct)) (chain (one Entry770.correct) (one Entry771.correct)))
#print axioms run768
end Joint104.Literal.AngularCompletion
