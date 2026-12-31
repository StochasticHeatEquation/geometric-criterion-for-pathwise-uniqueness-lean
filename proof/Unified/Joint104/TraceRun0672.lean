import Unified.Joint104.Knots295
import Unified.Joint104.Ranges05
import Unified.Joint104.ScanBasisJ295P0D1At0
import Unified.Joint104.ScanBasisJ295P0D1At1
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry672
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[32]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[32]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry672
namespace Joint104.Literal.AngularCompletion.Entry672
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295P0D1B0.xs ++ BasisJ295P0D1B32.xs ++ BasisJ295P0D1B64.xs ++ BasisJ295P0D1B96.xs ++ BasisJ295P0D1B128.xs ++ BasisJ295P0D1B160.xs ++ BasisJ295P0D1B192.xs ++ BasisJ295P0D1B224.xs ++ BasisJ295P0D1B256.xs ++ BasisJ295P0D1B288.xs ++ BasisJ295P0D1B320.xs ++ BasisJ295P0D1B352.xs ++ BasisJ295P0D1B384.xs ++ BasisJ295P0D1B416.xs ++ BasisJ295P0D1B448.xs ++ BasisJ295P0D1B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295P0D1B0.proved BasisJ295P0D1B32.proved) BasisJ295P0D1B64.proved) BasisJ295P0D1B96.proved) BasisJ295P0D1B128.proved) BasisJ295P0D1B160.proved) BasisJ295P0D1B192.proved) BasisJ295P0D1B224.proved) BasisJ295P0D1B256.proved) BasisJ295P0D1B288.proved) BasisJ295P0D1B320.proved) BasisJ295P0D1B352.proved) BasisJ295P0D1B384.proved) BasisJ295P0D1B416.proved) BasisJ295P0D1B448.proved) BasisJ295P0D1B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry672

namespace Joint104.Literal.AngularCompletion.Entry672
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(88240800279038791, 752653032462817)]
def process := scan 0 227 57 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry672

namespace Joint104.Literal.AngularCompletion.Entry672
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
end Joint104.Literal.AngularCompletion.Entry672
namespace Joint104.Literal.AngularCompletion.Entry672
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 32 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry672

namespace Joint104.Literal.AngularCompletion.Entry673
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[33]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[33]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry673
namespace Joint104.Literal.AngularCompletion.Entry673
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295P0D1B0.xs ++ BasisJ295P0D1B32.xs ++ BasisJ295P0D1B64.xs ++ BasisJ295P0D1B96.xs ++ BasisJ295P0D1B128.xs ++ BasisJ295P0D1B160.xs ++ BasisJ295P0D1B192.xs ++ BasisJ295P0D1B224.xs ++ BasisJ295P0D1B256.xs ++ BasisJ295P0D1B288.xs ++ BasisJ295P0D1B320.xs ++ BasisJ295P0D1B352.xs ++ BasisJ295P0D1B384.xs ++ BasisJ295P0D1B416.xs ++ BasisJ295P0D1B448.xs ++ BasisJ295P0D1B480.xs ++ BasisJ295P0D1B512.xs ++ BasisJ295P0D1B544.xs ++ BasisJ295P0D1B576.xs ++ BasisJ295P0D1B608.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295P0D1B0.proved BasisJ295P0D1B32.proved) BasisJ295P0D1B64.proved) BasisJ295P0D1B96.proved) BasisJ295P0D1B128.proved) BasisJ295P0D1B160.proved) BasisJ295P0D1B192.proved) BasisJ295P0D1B224.proved) BasisJ295P0D1B256.proved) BasisJ295P0D1B288.proved) BasisJ295P0D1B320.proved) BasisJ295P0D1B352.proved) BasisJ295P0D1B384.proved) BasisJ295P0D1B416.proved) BasisJ295P0D1B448.proved) BasisJ295P0D1B480.proved) BasisJ295P0D1B512.proved) BasisJ295P0D1B544.proved) BasisJ295P0D1B576.proved) BasisJ295P0D1B608.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry673

namespace Joint104.Literal.AngularCompletion.Entry673
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(1392937501238029, 830006899813487)]
def process := scan 0 233 51 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 233 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 233 := both.1
theorem last : terminal angle 233 51 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry673

namespace Joint104.Literal.AngularCompletion.Entry673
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
end Joint104.Literal.AngularCompletion.Entry673
namespace Joint104.Literal.AngularCompletion.Entry673
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 33 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry673

namespace Joint104.Literal.AngularCompletion.Entry674
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[34]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[34]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry674
namespace Joint104.Literal.AngularCompletion.Entry674
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295P0D1B0.xs ++ BasisJ295P0D1B32.xs ++ BasisJ295P0D1B64.xs ++ BasisJ295P0D1B96.xs ++ BasisJ295P0D1B128.xs ++ BasisJ295P0D1B160.xs ++ BasisJ295P0D1B192.xs ++ BasisJ295P0D1B224.xs ++ BasisJ295P0D1B256.xs ++ BasisJ295P0D1B288.xs ++ BasisJ295P0D1B320.xs ++ BasisJ295P0D1B352.xs ++ BasisJ295P0D1B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295P0D1B0.proved BasisJ295P0D1B32.proved) BasisJ295P0D1B64.proved) BasisJ295P0D1B96.proved) BasisJ295P0D1B128.proved) BasisJ295P0D1B160.proved) BasisJ295P0D1B192.proved) BasisJ295P0D1B224.proved) BasisJ295P0D1B256.proved) BasisJ295P0D1B288.proved) BasisJ295P0D1B320.proved) BasisJ295P0D1B352.proved) BasisJ295P0D1B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry674

namespace Joint104.Literal.AngularCompletion.Entry674
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(14411521376861570, 6561066026006194)]
def process := scan 0 228 54 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry674

namespace Joint104.Literal.AngularCompletion.Entry674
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
end Joint104.Literal.AngularCompletion.Entry674
namespace Joint104.Literal.AngularCompletion.Entry674
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 34 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry674

namespace Joint104.Literal.AngularCompletion.Entry675
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[35]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[35]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry675
namespace Joint104.Literal.AngularCompletion.Entry675
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295P0D1B0.xs ++ BasisJ295P0D1B32.xs ++ BasisJ295P0D1B64.xs ++ BasisJ295P0D1B96.xs ++ BasisJ295P0D1B128.xs ++ BasisJ295P0D1B160.xs ++ BasisJ295P0D1B192.xs ++ BasisJ295P0D1B224.xs ++ BasisJ295P0D1B256.xs ++ BasisJ295P0D1B288.xs ++ BasisJ295P0D1B320.xs ++ BasisJ295P0D1B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295P0D1B0.proved BasisJ295P0D1B32.proved) BasisJ295P0D1B64.proved) BasisJ295P0D1B96.proved) BasisJ295P0D1B128.proved) BasisJ295P0D1B160.proved) BasisJ295P0D1B192.proved) BasisJ295P0D1B224.proved) BasisJ295P0D1B256.proved) BasisJ295P0D1B288.proved) BasisJ295P0D1B320.proved) BasisJ295P0D1B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry675

namespace Joint104.Literal.AngularCompletion.Entry675
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(28823055882458413, 4773622303647576)]
def process := scan 0 227 55 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry675

namespace Joint104.Literal.AngularCompletion.Entry675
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
end Joint104.Literal.AngularCompletion.Entry675
namespace Joint104.Literal.AngularCompletion.Entry675
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 35 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry675

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run672 : Run Joint104.Angular.Entries05 Angular.bounds05 32 4 :=
  (chain (chain (one Entry672.correct) (one Entry673.correct)) (chain (one Entry674.correct) (one Entry675.correct)))
#print axioms run672
end Joint104.Literal.AngularCompletion
