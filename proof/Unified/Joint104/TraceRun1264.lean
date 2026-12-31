import Unified.Joint104.Knots334
import Unified.Joint104.Ranges09
import Unified.Joint104.ScanBasisJ334N11D20At0
import Unified.Joint104.ScanBasisJ334N19D20At0
import Unified.Joint104.ScanBasisJ334P9D1At0
import Unified.Joint104.ScanBasisJ334P9D1At1
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1264
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries09[112]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds09[112]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1264
namespace Joint104.Literal.AngularCompletion.Entry1264
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ334P9D1B0.xs ++ BasisJ334P9D1B32.xs ++ BasisJ334P9D1B64.xs ++ BasisJ334P9D1B96.xs ++ BasisJ334P9D1B128.xs ++ BasisJ334P9D1B160.xs ++ BasisJ334P9D1B192.xs ++ BasisJ334P9D1B224.xs ++ BasisJ334P9D1B256.xs ++ BasisJ334P9D1B288.xs ++ BasisJ334P9D1B320.xs ++ BasisJ334P9D1B352.xs ++ BasisJ334P9D1B384.xs ++ BasisJ334P9D1B416.xs ++ BasisJ334P9D1B448.xs ++ BasisJ334P9D1B480.xs ++ BasisJ334P9D1B512.xs ++ BasisJ334P9D1B544.xs ++ BasisJ334P9D1B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ334P9D1B0.proved BasisJ334P9D1B32.proved) BasisJ334P9D1B64.proved) BasisJ334P9D1B96.proved) BasisJ334P9D1B128.proved) BasisJ334P9D1B160.proved) BasisJ334P9D1B192.proved) BasisJ334P9D1B224.proved) BasisJ334P9D1B256.proved) BasisJ334P9D1B288.proved) BasisJ334P9D1B320.proved) BasisJ334P9D1B352.proved) BasisJ334P9D1B384.proved) BasisJ334P9D1B416.proved) BasisJ334P9D1B448.proved) BasisJ334P9D1B480.proved) BasisJ334P9D1B512.proved) BasisJ334P9D1B544.proved) BasisJ334P9D1B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1264

namespace Joint104.Literal.AngularCompletion.Entry1264
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(1452514303152620, 1103376599488768)]
def process := scan 0 232 51 points grid334.pick
def shifts := List.range 1
theorem both : degree 0 points = 232 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 232 := both.1
theorem last : terminal angle 232 51 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1264

namespace Joint104.Literal.AngularCompletion.Entry1264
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
end Joint104.Literal.AngularCompletion.Entry1264
namespace Joint104.Literal.AngularCompletion.Entry1264
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries09 bounds09 112 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1264

namespace Joint104.Literal.AngularCompletion.Entry1265
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries09[113]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds09[113]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1265
namespace Joint104.Literal.AngularCompletion.Entry1265
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ334N19D20B0.xs ++ BasisJ334N19D20B32.xs ++ BasisJ334N19D20B64.xs ++ BasisJ334N19D20B96.xs ++ BasisJ334N19D20B128.xs ++ BasisJ334N19D20B160.xs ++ BasisJ334N19D20B192.xs ++ BasisJ334N19D20B224.xs ++ BasisJ334N19D20B256.xs ++ BasisJ334N19D20B288.xs ++ BasisJ334N19D20B320.xs ++ BasisJ334N19D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ334N19D20B0.proved BasisJ334N19D20B32.proved) BasisJ334N19D20B64.proved) BasisJ334N19D20B96.proved) BasisJ334N19D20B128.proved) BasisJ334N19D20B160.proved) BasisJ334N19D20B192.proved) BasisJ334N19D20B224.proved) BasisJ334N19D20B256.proved) BasisJ334N19D20B288.proved) BasisJ334N19D20B320.proved) BasisJ334N19D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1265

namespace Joint104.Literal.AngularCompletion.Entry1265
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(136156278210534328, 1739892547771654)]
def process := scan 0 226 57 points grid334.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1265

namespace Joint104.Literal.AngularCompletion.Entry1265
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
end Joint104.Literal.AngularCompletion.Entry1265
namespace Joint104.Literal.AngularCompletion.Entry1265
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries09 bounds09 113 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1265

namespace Joint104.Literal.AngularCompletion.Entry1266
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries09[114]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds09[114]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1266
namespace Joint104.Literal.AngularCompletion.Entry1266
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ334N19D20B0.xs ++ BasisJ334N19D20B32.xs ++ BasisJ334N19D20B64.xs ++ BasisJ334N19D20B96.xs ++ BasisJ334N19D20B128.xs ++ BasisJ334N19D20B160.xs ++ BasisJ334N19D20B192.xs ++ BasisJ334N19D20B224.xs ++ BasisJ334N19D20B256.xs ++ BasisJ334N19D20B288.xs ++ BasisJ334N19D20B320.xs ++ BasisJ334N19D20B352.xs ++ BasisJ334N19D20B384.xs ++ BasisJ334N19D20B416.xs ++ BasisJ334N19D20B448.xs ++ BasisJ334N19D20B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ334N19D20B0.proved BasisJ334N19D20B32.proved) BasisJ334N19D20B64.proved) BasisJ334N19D20B96.proved) BasisJ334N19D20B128.proved) BasisJ334N19D20B160.proved) BasisJ334N19D20B192.proved) BasisJ334N19D20B224.proved) BasisJ334N19D20B256.proved) BasisJ334N19D20B288.proved) BasisJ334N19D20B320.proved) BasisJ334N19D20B352.proved) BasisJ334N19D20B384.proved) BasisJ334N19D20B416.proved) BasisJ334N19D20B448.proved) BasisJ334N19D20B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1266

namespace Joint104.Literal.AngularCompletion.Entry1266
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(72333761050887852, 111110857410265)]
def process := scan 0 229 57 points grid334.pick
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1266

namespace Joint104.Literal.AngularCompletion.Entry1266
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
end Joint104.Literal.AngularCompletion.Entry1266
namespace Joint104.Literal.AngularCompletion.Entry1266
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries09 bounds09 114 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1266

namespace Joint104.Literal.AngularCompletion.Entry1267
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries09[115]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds09[115]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1267
namespace Joint104.Literal.AngularCompletion.Entry1267
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ334N11D20B0.xs ++ BasisJ334N11D20B32.xs ++ BasisJ334N11D20B64.xs ++ BasisJ334N11D20B96.xs ++ BasisJ334N11D20B128.xs ++ BasisJ334N11D20B160.xs ++ BasisJ334N11D20B192.xs ++ BasisJ334N11D20B224.xs ++ BasisJ334N11D20B256.xs ++ BasisJ334N11D20B288.xs ++ BasisJ334N11D20B320.xs ++ BasisJ334N11D20B352.xs ++ BasisJ334N11D20B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ334N11D20B0.proved BasisJ334N11D20B32.proved) BasisJ334N11D20B64.proved) BasisJ334N11D20B96.proved) BasisJ334N11D20B128.proved) BasisJ334N11D20B160.proved) BasisJ334N11D20B192.proved) BasisJ334N11D20B224.proved) BasisJ334N11D20B256.proved) BasisJ334N11D20B288.proved) BasisJ334N11D20B320.proved) BasisJ334N11D20B352.proved) BasisJ334N11D20B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1267

namespace Joint104.Literal.AngularCompletion.Entry1267
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(27861386067129561, 2439391465124508)]
def process := scan 0 228 55 points grid334.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1267

namespace Joint104.Literal.AngularCompletion.Entry1267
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
end Joint104.Literal.AngularCompletion.Entry1267
namespace Joint104.Literal.AngularCompletion.Entry1267
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries09 bounds09 115 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1267

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1264 : Run Joint104.Angular.Entries09 Angular.bounds09 112 4 :=
  (chain (chain (one Entry1264.correct) (one Entry1265.correct)) (chain (one Entry1266.correct) (one Entry1267.correct)))
#print axioms run1264
end Joint104.Literal.AngularCompletion
