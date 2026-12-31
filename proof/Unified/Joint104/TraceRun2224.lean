import Unified.Joint104.Knots435
import Unified.Joint104.Ranges17
import Unified.Joint104.ScanBasisJ435P0D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry2224
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries17[48]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds17[48]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2224
namespace Joint104.Literal.AngularCompletion.Entry2224
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ435P0D1B0.xs ++ BasisJ435P0D1B32.xs ++ BasisJ435P0D1B64.xs ++ BasisJ435P0D1B96.xs ++ BasisJ435P0D1B128.xs ++ BasisJ435P0D1B160.xs ++ BasisJ435P0D1B192.xs ++ BasisJ435P0D1B224.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ435P0D1B0.proved BasisJ435P0D1B32.proved) BasisJ435P0D1B64.proved) BasisJ435P0D1B96.proved) BasisJ435P0D1B128.proved) BasisJ435P0D1B160.proved) BasisJ435P0D1B192.proved) BasisJ435P0D1B224.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2224

namespace Joint104.Literal.AngularCompletion.Entry2224
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(72057700458924582, 980996983265450)]
def process := scan 0 225 57 points grid435.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2224

namespace Joint104.Literal.AngularCompletion.Entry2224
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid435.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots435,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid435.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry2224
namespace Joint104.Literal.AngularCompletion.Entry2224
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries17 bounds17 48 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2224

namespace Joint104.Literal.AngularCompletion.Entry2225
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries17[49]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds17[49]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2225
namespace Joint104.Literal.AngularCompletion.Entry2225
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ435P0D1B0.xs ++ BasisJ435P0D1B32.xs ++ BasisJ435P0D1B64.xs ++ BasisJ435P0D1B96.xs ++ BasisJ435P0D1B128.xs ++ BasisJ435P0D1B160.xs ++ BasisJ435P0D1B192.xs ++ BasisJ435P0D1B224.xs ++ BasisJ435P0D1B256.xs ++ BasisJ435P0D1B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ435P0D1B0.proved BasisJ435P0D1B32.proved) BasisJ435P0D1B64.proved) BasisJ435P0D1B96.proved) BasisJ435P0D1B128.proved) BasisJ435P0D1B160.proved) BasisJ435P0D1B192.proved) BasisJ435P0D1B224.proved) BasisJ435P0D1B256.proved) BasisJ435P0D1B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2225

namespace Joint104.Literal.AngularCompletion.Entry2225
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(72079773972400632, 1476334350729324)]
def process := scan 0 225 57 points grid435.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2225

namespace Joint104.Literal.AngularCompletion.Entry2225
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid435.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots435,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid435.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry2225
namespace Joint104.Literal.AngularCompletion.Entry2225
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries17 bounds17 49 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2225

namespace Joint104.Literal.AngularCompletion.Entry2226
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries17[50]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds17[50]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2226
namespace Joint104.Literal.AngularCompletion.Entry2226
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ435P0D1B0.xs ++ BasisJ435P0D1B32.xs ++ BasisJ435P0D1B64.xs ++ BasisJ435P0D1B96.xs ++ BasisJ435P0D1B128.xs ++ BasisJ435P0D1B160.xs ++ BasisJ435P0D1B192.xs ++ BasisJ435P0D1B224.xs ++ BasisJ435P0D1B256.xs ++ BasisJ435P0D1B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ435P0D1B0.proved BasisJ435P0D1B32.proved) BasisJ435P0D1B64.proved) BasisJ435P0D1B96.proved) BasisJ435P0D1B128.proved) BasisJ435P0D1B160.proved) BasisJ435P0D1B192.proved) BasisJ435P0D1B224.proved) BasisJ435P0D1B256.proved) BasisJ435P0D1B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2226

namespace Joint104.Literal.AngularCompletion.Entry2226
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(72582500039274514, 1648766198252958)]
def process := scan 0 225 57 points grid435.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2226

namespace Joint104.Literal.AngularCompletion.Entry2226
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid435.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots435,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid435.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry2226
namespace Joint104.Literal.AngularCompletion.Entry2226
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries17 bounds17 50 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2226

namespace Joint104.Literal.AngularCompletion.Entry2227
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries17[51]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds17[51]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2227
namespace Joint104.Literal.AngularCompletion.Entry2227
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ435P0D1B0.xs ++ BasisJ435P0D1B32.xs ++ BasisJ435P0D1B64.xs ++ BasisJ435P0D1B96.xs ++ BasisJ435P0D1B128.xs ++ BasisJ435P0D1B160.xs ++ BasisJ435P0D1B192.xs ++ BasisJ435P0D1B224.xs ++ BasisJ435P0D1B256.xs ++ BasisJ435P0D1B288.xs ++ BasisJ435P0D1B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ435P0D1B0.proved BasisJ435P0D1B32.proved) BasisJ435P0D1B64.proved) BasisJ435P0D1B96.proved) BasisJ435P0D1B128.proved) BasisJ435P0D1B160.proved) BasisJ435P0D1B192.proved) BasisJ435P0D1B224.proved) BasisJ435P0D1B256.proved) BasisJ435P0D1B288.proved) BasisJ435P0D1B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2227

namespace Joint104.Literal.AngularCompletion.Entry2227
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(73738627334353781, 1851037434039946)]
def process := scan 0 225 57 points grid435.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2227

namespace Joint104.Literal.AngularCompletion.Entry2227
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid435.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots435,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid435.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry2227
namespace Joint104.Literal.AngularCompletion.Entry2227
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries17 bounds17 51 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2227

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run2224 : Run Joint104.Angular.Entries17 Angular.bounds17 48 4 :=
  (chain (chain (one Entry2224.correct) (one Entry2225.correct)) (chain (one Entry2226.correct) (one Entry2227.correct)))
#print axioms run2224
end Joint104.Literal.AngularCompletion
