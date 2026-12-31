import Unified.Joint104.Knots295
import Unified.Joint104.Ranges05
import Unified.Joint104.ScanBasisJ295N19D20At0
import Unified.Joint104.ScanBasisJ295N19D20At1
import Unified.Joint104.ScanBasisJ295P0D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry676
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[36]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[36]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry676
namespace Joint104.Literal.AngularCompletion.Entry676
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295P0D1B0.xs ++ BasisJ295P0D1B32.xs ++ BasisJ295P0D1B64.xs ++ BasisJ295P0D1B96.xs ++ BasisJ295P0D1B128.xs ++ BasisJ295P0D1B160.xs ++ BasisJ295P0D1B192.xs ++ BasisJ295P0D1B224.xs ++ BasisJ295P0D1B256.xs ++ BasisJ295P0D1B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295P0D1B0.proved BasisJ295P0D1B32.proved) BasisJ295P0D1B64.proved) BasisJ295P0D1B96.proved) BasisJ295P0D1B128.proved) BasisJ295P0D1B160.proved) BasisJ295P0D1B192.proved) BasisJ295P0D1B224.proved) BasisJ295P0D1B256.proved) BasisJ295P0D1B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry676

namespace Joint104.Literal.AngularCompletion.Entry676
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(57646146155900760, 3788934532730142)]
def process := scan 0 226 56 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 56 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry676

namespace Joint104.Literal.AngularCompletion.Entry676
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
end Joint104.Literal.AngularCompletion.Entry676
namespace Joint104.Literal.AngularCompletion.Entry676
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 36 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry676

namespace Joint104.Literal.AngularCompletion.Entry677
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[37]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[37]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry677
namespace Joint104.Literal.AngularCompletion.Entry677
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295N19D20B0.xs ++ BasisJ295N19D20B32.xs ++ BasisJ295N19D20B64.xs ++ BasisJ295N19D20B96.xs ++ BasisJ295N19D20B128.xs ++ BasisJ295N19D20B160.xs ++ BasisJ295N19D20B192.xs ++ BasisJ295N19D20B224.xs ++ BasisJ295N19D20B256.xs ++ BasisJ295N19D20B288.xs ++ BasisJ295N19D20B320.xs ++ BasisJ295N19D20B352.xs ++ BasisJ295N19D20B384.xs ++ BasisJ295N19D20B416.xs ++ BasisJ295N19D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295N19D20B0.proved BasisJ295N19D20B32.proved) BasisJ295N19D20B64.proved) BasisJ295N19D20B96.proved) BasisJ295N19D20B128.proved) BasisJ295N19D20B160.proved) BasisJ295N19D20B192.proved) BasisJ295N19D20B224.proved) BasisJ295N19D20B256.proved) BasisJ295N19D20B288.proved) BasisJ295N19D20B320.proved) BasisJ295N19D20B352.proved) BasisJ295N19D20B384.proved) BasisJ295N19D20B416.proved) BasisJ295N19D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry677

namespace Joint104.Literal.AngularCompletion.Entry677
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(91052866710935613, 228310933269908)]
def process := scan 0 228 57 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry677

namespace Joint104.Literal.AngularCompletion.Entry677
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
end Joint104.Literal.AngularCompletion.Entry677
namespace Joint104.Literal.AngularCompletion.Entry677
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 37 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry677

namespace Joint104.Literal.AngularCompletion.Entry678
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[38]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[38]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry678
namespace Joint104.Literal.AngularCompletion.Entry678
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295N19D20B0.xs ++ BasisJ295N19D20B32.xs ++ BasisJ295N19D20B64.xs ++ BasisJ295N19D20B96.xs ++ BasisJ295N19D20B128.xs ++ BasisJ295N19D20B160.xs ++ BasisJ295N19D20B192.xs ++ BasisJ295N19D20B224.xs ++ BasisJ295N19D20B256.xs ++ BasisJ295N19D20B288.xs ++ BasisJ295N19D20B320.xs ++ BasisJ295N19D20B352.xs ++ BasisJ295N19D20B384.xs ++ BasisJ295N19D20B416.xs ++ BasisJ295N19D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295N19D20B0.proved BasisJ295N19D20B32.proved) BasisJ295N19D20B64.proved) BasisJ295N19D20B96.proved) BasisJ295N19D20B128.proved) BasisJ295N19D20B160.proved) BasisJ295N19D20B192.proved) BasisJ295N19D20B224.proved) BasisJ295N19D20B256.proved) BasisJ295N19D20B288.proved) BasisJ295N19D20B320.proved) BasisJ295N19D20B352.proved) BasisJ295N19D20B384.proved) BasisJ295N19D20B416.proved) BasisJ295N19D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry678

namespace Joint104.Literal.AngularCompletion.Entry678
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(72841670926269354, 231183708234540)]
def process := scan 0 227 57 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry678

namespace Joint104.Literal.AngularCompletion.Entry678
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
end Joint104.Literal.AngularCompletion.Entry678
namespace Joint104.Literal.AngularCompletion.Entry678
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 38 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry678

namespace Joint104.Literal.AngularCompletion.Entry679
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[39]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[39]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry679
namespace Joint104.Literal.AngularCompletion.Entry679
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295N19D20B0.xs ++ BasisJ295N19D20B32.xs ++ BasisJ295N19D20B64.xs ++ BasisJ295N19D20B96.xs ++ BasisJ295N19D20B128.xs ++ BasisJ295N19D20B160.xs ++ BasisJ295N19D20B192.xs ++ BasisJ295N19D20B224.xs ++ BasisJ295N19D20B256.xs ++ BasisJ295N19D20B288.xs ++ BasisJ295N19D20B320.xs ++ BasisJ295N19D20B352.xs ++ BasisJ295N19D20B384.xs ++ BasisJ295N19D20B416.xs ++ BasisJ295N19D20B448.xs ++ BasisJ295N19D20B480.xs ++ BasisJ295N19D20B512.xs ++ BasisJ295N19D20B544.xs ++ BasisJ295N19D20B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295N19D20B0.proved BasisJ295N19D20B32.proved) BasisJ295N19D20B64.proved) BasisJ295N19D20B96.proved) BasisJ295N19D20B128.proved) BasisJ295N19D20B160.proved) BasisJ295N19D20B192.proved) BasisJ295N19D20B224.proved) BasisJ295N19D20B256.proved) BasisJ295N19D20B288.proved) BasisJ295N19D20B320.proved) BasisJ295N19D20B352.proved) BasisJ295N19D20B384.proved) BasisJ295N19D20B416.proved) BasisJ295N19D20B448.proved) BasisJ295N19D20B480.proved) BasisJ295N19D20B512.proved) BasisJ295N19D20B544.proved) BasisJ295N19D20B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry679

namespace Joint104.Literal.AngularCompletion.Entry679
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(9674392720233975, 105775384780192)]
def process := scan 0 232 54 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 232 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 232 := both.1
theorem last : terminal angle 232 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry679

namespace Joint104.Literal.AngularCompletion.Entry679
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
end Joint104.Literal.AngularCompletion.Entry679
namespace Joint104.Literal.AngularCompletion.Entry679
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 39 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry679

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run676 : Run Joint104.Angular.Entries05 Angular.bounds05 36 4 :=
  (chain (chain (one Entry676.correct) (one Entry677.correct)) (chain (one Entry678.correct) (one Entry679.correct)))
#print axioms run676
end Joint104.Literal.AngularCompletion
