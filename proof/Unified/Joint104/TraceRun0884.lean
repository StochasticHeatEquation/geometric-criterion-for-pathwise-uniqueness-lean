import Unified.Joint104.Knots315
import Unified.Joint104.Ranges06
import Unified.Joint104.ScanBasisJ315P0D1At0
import Unified.Joint104.ScanBasisJ315P0D1At1
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry884
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries06[116]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds06[116]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry884
namespace Joint104.Literal.AngularCompletion.Entry884
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315P0D1B0.xs ++ BasisJ315P0D1B32.xs ++ BasisJ315P0D1B64.xs ++ BasisJ315P0D1B96.xs ++ BasisJ315P0D1B128.xs ++ BasisJ315P0D1B160.xs ++ BasisJ315P0D1B192.xs ++ BasisJ315P0D1B224.xs ++ BasisJ315P0D1B256.xs ++ BasisJ315P0D1B288.xs ++ BasisJ315P0D1B320.xs ++ BasisJ315P0D1B352.xs ++ BasisJ315P0D1B384.xs ++ BasisJ315P0D1B416.xs ++ BasisJ315P0D1B448.xs ++ BasisJ315P0D1B480.xs ++ BasisJ315P0D1B512.xs ++ BasisJ315P0D1B544.xs ++ BasisJ315P0D1B576.xs ++ BasisJ315P0D1B608.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315P0D1B0.proved BasisJ315P0D1B32.proved) BasisJ315P0D1B64.proved) BasisJ315P0D1B96.proved) BasisJ315P0D1B128.proved) BasisJ315P0D1B160.proved) BasisJ315P0D1B192.proved) BasisJ315P0D1B224.proved) BasisJ315P0D1B256.proved) BasisJ315P0D1B288.proved) BasisJ315P0D1B320.proved) BasisJ315P0D1B352.proved) BasisJ315P0D1B384.proved) BasisJ315P0D1B416.proved) BasisJ315P0D1B448.proved) BasisJ315P0D1B480.proved) BasisJ315P0D1B512.proved) BasisJ315P0D1B544.proved) BasisJ315P0D1B576.proved) BasisJ315P0D1B608.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry884

namespace Joint104.Literal.AngularCompletion.Entry884
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(1227229458994110, 603583770246851)]
def process := scan 0 233 51 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 233 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 233 := both.1
theorem last : terminal angle 233 51 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry884

namespace Joint104.Literal.AngularCompletion.Entry884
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
end Joint104.Literal.AngularCompletion.Entry884
namespace Joint104.Literal.AngularCompletion.Entry884
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries06 bounds06 116 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry884

namespace Joint104.Literal.AngularCompletion.Entry885
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries06[117]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds06[117]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry885
namespace Joint104.Literal.AngularCompletion.Entry885
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315P0D1B0.xs ++ BasisJ315P0D1B32.xs ++ BasisJ315P0D1B64.xs ++ BasisJ315P0D1B96.xs ++ BasisJ315P0D1B128.xs ++ BasisJ315P0D1B160.xs ++ BasisJ315P0D1B192.xs ++ BasisJ315P0D1B224.xs ++ BasisJ315P0D1B256.xs ++ BasisJ315P0D1B288.xs ++ BasisJ315P0D1B320.xs ++ BasisJ315P0D1B352.xs ++ BasisJ315P0D1B384.xs ++ BasisJ315P0D1B416.xs ++ BasisJ315P0D1B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315P0D1B0.proved BasisJ315P0D1B32.proved) BasisJ315P0D1B64.proved) BasisJ315P0D1B96.proved) BasisJ315P0D1B128.proved) BasisJ315P0D1B160.proved) BasisJ315P0D1B192.proved) BasisJ315P0D1B224.proved) BasisJ315P0D1B256.proved) BasisJ315P0D1B288.proved) BasisJ315P0D1B320.proved) BasisJ315P0D1B352.proved) BasisJ315P0D1B384.proved) BasisJ315P0D1B416.proved) BasisJ315P0D1B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry885

namespace Joint104.Literal.AngularCompletion.Entry885
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(7791228245032965, 10314979911920290)]
def process := scan 0 229 53 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 53 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry885

namespace Joint104.Literal.AngularCompletion.Entry885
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
end Joint104.Literal.AngularCompletion.Entry885
namespace Joint104.Literal.AngularCompletion.Entry885
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries06 bounds06 117 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry885

namespace Joint104.Literal.AngularCompletion.Entry886
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries06[118]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds06[118]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry886
namespace Joint104.Literal.AngularCompletion.Entry886
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315P0D1B0.xs ++ BasisJ315P0D1B32.xs ++ BasisJ315P0D1B64.xs ++ BasisJ315P0D1B96.xs ++ BasisJ315P0D1B128.xs ++ BasisJ315P0D1B160.xs ++ BasisJ315P0D1B192.xs ++ BasisJ315P0D1B224.xs ++ BasisJ315P0D1B256.xs ++ BasisJ315P0D1B288.xs ++ BasisJ315P0D1B320.xs ++ BasisJ315P0D1B352.xs ++ BasisJ315P0D1B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315P0D1B0.proved BasisJ315P0D1B32.proved) BasisJ315P0D1B64.proved) BasisJ315P0D1B96.proved) BasisJ315P0D1B128.proved) BasisJ315P0D1B160.proved) BasisJ315P0D1B192.proved) BasisJ315P0D1B224.proved) BasisJ315P0D1B256.proved) BasisJ315P0D1B288.proved) BasisJ315P0D1B320.proved) BasisJ315P0D1B352.proved) BasisJ315P0D1B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry886

namespace Joint104.Literal.AngularCompletion.Entry886
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(14411523959342260, 6486752026728376)]
def process := scan 0 228 54 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry886

namespace Joint104.Literal.AngularCompletion.Entry886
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
end Joint104.Literal.AngularCompletion.Entry886
namespace Joint104.Literal.AngularCompletion.Entry886
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries06 bounds06 118 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry886

namespace Joint104.Literal.AngularCompletion.Entry887
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries06[119]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds06[119]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry887
namespace Joint104.Literal.AngularCompletion.Entry887
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315P0D1B0.xs ++ BasisJ315P0D1B32.xs ++ BasisJ315P0D1B64.xs ++ BasisJ315P0D1B96.xs ++ BasisJ315P0D1B128.xs ++ BasisJ315P0D1B160.xs ++ BasisJ315P0D1B192.xs ++ BasisJ315P0D1B224.xs ++ BasisJ315P0D1B256.xs ++ BasisJ315P0D1B288.xs ++ BasisJ315P0D1B320.xs ++ BasisJ315P0D1B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315P0D1B0.proved BasisJ315P0D1B32.proved) BasisJ315P0D1B64.proved) BasisJ315P0D1B96.proved) BasisJ315P0D1B128.proved) BasisJ315P0D1B160.proved) BasisJ315P0D1B192.proved) BasisJ315P0D1B224.proved) BasisJ315P0D1B256.proved) BasisJ315P0D1B288.proved) BasisJ315P0D1B320.proved) BasisJ315P0D1B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry887

namespace Joint104.Literal.AngularCompletion.Entry887
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(28823061047363329, 4865424135685068)]
def process := scan 0 227 55 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry887

namespace Joint104.Literal.AngularCompletion.Entry887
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
end Joint104.Literal.AngularCompletion.Entry887
namespace Joint104.Literal.AngularCompletion.Entry887
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries06 bounds06 119 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry887

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run884 : Run Joint104.Angular.Entries06 Angular.bounds06 116 4 :=
  (chain (chain (one Entry884.correct) (one Entry885.correct)) (chain (one Entry886.correct) (one Entry887.correct)))
#print axioms run884
end Joint104.Literal.AngularCompletion
