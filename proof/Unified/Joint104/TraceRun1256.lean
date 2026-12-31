import Unified.Joint104.Knots334
import Unified.Joint104.Ranges09
import Unified.Joint104.ScanBasisJ334N19D20At0
import Unified.Joint104.ScanBasisJ334N19D20At1
import Unified.Joint104.ScanBasisJ334P0D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1256
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries09[104]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds09[104]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1256
namespace Joint104.Literal.AngularCompletion.Entry1256
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ334P0D1B0.xs ++ BasisJ334P0D1B32.xs ++ BasisJ334P0D1B64.xs ++ BasisJ334P0D1B96.xs ++ BasisJ334P0D1B128.xs ++ BasisJ334P0D1B160.xs ++ BasisJ334P0D1B192.xs ++ BasisJ334P0D1B224.xs ++ BasisJ334P0D1B256.xs ++ BasisJ334P0D1B288.xs ++ BasisJ334P0D1B320.xs ++ BasisJ334P0D1B352.xs ++ BasisJ334P0D1B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ334P0D1B0.proved BasisJ334P0D1B32.proved) BasisJ334P0D1B64.proved) BasisJ334P0D1B96.proved) BasisJ334P0D1B128.proved) BasisJ334P0D1B160.proved) BasisJ334P0D1B192.proved) BasisJ334P0D1B224.proved) BasisJ334P0D1B256.proved) BasisJ334P0D1B288.proved) BasisJ334P0D1B320.proved) BasisJ334P0D1B352.proved) BasisJ334P0D1B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1256

namespace Joint104.Literal.AngularCompletion.Entry1256
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(14411526340981480, 6439132272777501)]
def process := scan 0 228 54 points grid334.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1256

namespace Joint104.Literal.AngularCompletion.Entry1256
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid334.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots334,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid334.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1256
namespace Joint104.Literal.AngularCompletion.Entry1256
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries09 bounds09 104 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1256

namespace Joint104.Literal.AngularCompletion.Entry1257
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries09[105]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds09[105]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1257
namespace Joint104.Literal.AngularCompletion.Entry1257
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ334P0D1B0.xs ++ BasisJ334P0D1B32.xs ++ BasisJ334P0D1B64.xs ++ BasisJ334P0D1B96.xs ++ BasisJ334P0D1B128.xs ++ BasisJ334P0D1B160.xs ++ BasisJ334P0D1B192.xs ++ BasisJ334P0D1B224.xs ++ BasisJ334P0D1B256.xs ++ BasisJ334P0D1B288.xs ++ BasisJ334P0D1B320.xs ++ BasisJ334P0D1B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ334P0D1B0.proved BasisJ334P0D1B32.proved) BasisJ334P0D1B64.proved) BasisJ334P0D1B96.proved) BasisJ334P0D1B128.proved) BasisJ334P0D1B160.proved) BasisJ334P0D1B192.proved) BasisJ334P0D1B224.proved) BasisJ334P0D1B256.proved) BasisJ334P0D1B288.proved) BasisJ334P0D1B320.proved) BasisJ334P0D1B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1257

namespace Joint104.Literal.AngularCompletion.Entry1257
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(28823065810589697, 4946537525148668)]
def process := scan 0 227 55 points grid334.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1257

namespace Joint104.Literal.AngularCompletion.Entry1257
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid334.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots334,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid334.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1257
namespace Joint104.Literal.AngularCompletion.Entry1257
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries09 bounds09 105 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1257

namespace Joint104.Literal.AngularCompletion.Entry1258
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries09[106]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds09[106]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1258
namespace Joint104.Literal.AngularCompletion.Entry1258
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ334N19D20B0.xs ++ BasisJ334N19D20B32.xs ++ BasisJ334N19D20B64.xs ++ BasisJ334N19D20B96.xs ++ BasisJ334N19D20B128.xs ++ BasisJ334N19D20B160.xs ++ BasisJ334N19D20B192.xs ++ BasisJ334N19D20B224.xs ++ BasisJ334N19D20B256.xs ++ BasisJ334N19D20B288.xs ++ BasisJ334N19D20B320.xs ++ BasisJ334N19D20B352.xs ++ BasisJ334N19D20B384.xs ++ BasisJ334N19D20B416.xs ++ BasisJ334N19D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ334N19D20B0.proved BasisJ334N19D20B32.proved) BasisJ334N19D20B64.proved) BasisJ334N19D20B96.proved) BasisJ334N19D20B128.proved) BasisJ334N19D20B160.proved) BasisJ334N19D20B192.proved) BasisJ334N19D20B224.proved) BasisJ334N19D20B256.proved) BasisJ334N19D20B288.proved) BasisJ334N19D20B320.proved) BasisJ334N19D20B352.proved) BasisJ334N19D20B384.proved) BasisJ334N19D20B416.proved) BasisJ334N19D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1258

namespace Joint104.Literal.AngularCompletion.Entry1258
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(136156094685473174, 3308406797531836)]
def process := scan 0 226 57 points grid334.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1258

namespace Joint104.Literal.AngularCompletion.Entry1258
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid334.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots334,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid334.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1258
namespace Joint104.Literal.AngularCompletion.Entry1258
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries09 bounds09 106 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1258

namespace Joint104.Literal.AngularCompletion.Entry1259
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries09[107]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds09[107]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1259
namespace Joint104.Literal.AngularCompletion.Entry1259
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ334N19D20B0.xs ++ BasisJ334N19D20B32.xs ++ BasisJ334N19D20B64.xs ++ BasisJ334N19D20B96.xs ++ BasisJ334N19D20B128.xs ++ BasisJ334N19D20B160.xs ++ BasisJ334N19D20B192.xs ++ BasisJ334N19D20B224.xs ++ BasisJ334N19D20B256.xs ++ BasisJ334N19D20B288.xs ++ BasisJ334N19D20B320.xs ++ BasisJ334N19D20B352.xs ++ BasisJ334N19D20B384.xs ++ BasisJ334N19D20B416.xs ++ BasisJ334N19D20B448.xs ++ BasisJ334N19D20B480.xs ++ BasisJ334N19D20B512.xs ++ BasisJ334N19D20B544.xs ++ BasisJ334N19D20B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ334N19D20B0.proved BasisJ334N19D20B32.proved) BasisJ334N19D20B64.proved) BasisJ334N19D20B96.proved) BasisJ334N19D20B128.proved) BasisJ334N19D20B160.proved) BasisJ334N19D20B192.proved) BasisJ334N19D20B224.proved) BasisJ334N19D20B256.proved) BasisJ334N19D20B288.proved) BasisJ334N19D20B320.proved) BasisJ334N19D20B352.proved) BasisJ334N19D20B384.proved) BasisJ334N19D20B416.proved) BasisJ334N19D20B448.proved) BasisJ334N19D20B480.proved) BasisJ334N19D20B512.proved) BasisJ334N19D20B544.proved) BasisJ334N19D20B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1259

namespace Joint104.Literal.AngularCompletion.Entry1259
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(9041717263781901, 112046419265506)]
def process := scan 0 232 54 points grid334.pick
def shifts := List.range 1
theorem both : degree 0 points = 232 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 232 := both.1
theorem last : terminal angle 232 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1259

namespace Joint104.Literal.AngularCompletion.Entry1259
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid334.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots334,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid334.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1259
namespace Joint104.Literal.AngularCompletion.Entry1259
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries09 bounds09 107 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1259

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1256 : Run Joint104.Angular.Entries09 Angular.bounds09 104 4 :=
  (chain (chain (one Entry1256.correct) (one Entry1257.correct)) (chain (one Entry1258.correct) (one Entry1259.correct)))
#print axioms run1256
end Joint104.Literal.AngularCompletion
