import Unified.Joint104.Knots322
import Unified.Joint104.Ranges08
import Unified.Joint104.ScanBasisJ322N11D20At0
import Unified.Joint104.ScanBasisJ322P13D20At0
import Unified.Joint104.ScanBasisJ322P5D2At0
import Unified.Joint104.ScanBasisJ322P9D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1128
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries08[104]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds08[104]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1128
namespace Joint104.Literal.AngularCompletion.Entry1128
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ322N11D20B0.xs ++ BasisJ322N11D20B32.xs ++ BasisJ322N11D20B64.xs ++ BasisJ322N11D20B96.xs ++ BasisJ322N11D20B128.xs ++ BasisJ322N11D20B160.xs ++ BasisJ322N11D20B192.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ322N11D20B0.proved BasisJ322N11D20B32.proved) BasisJ322N11D20B64.proved) BasisJ322N11D20B96.proved) BasisJ322N11D20B128.proved) BasisJ322N11D20B160.proved) BasisJ322N11D20B192.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1128

namespace Joint104.Literal.AngularCompletion.Entry1128
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(105461075976483139, 1814085579283485)]
def process := scan 0 224 57 points grid322.pick
def shifts := List.range 1
theorem both : degree 0 points = 224 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 224 := both.1
theorem last : terminal angle 224 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1128

namespace Joint104.Literal.AngularCompletion.Entry1128
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid322.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots322,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid322.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1128
namespace Joint104.Literal.AngularCompletion.Entry1128
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries08 bounds08 104 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1128

namespace Joint104.Literal.AngularCompletion.Entry1129
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries08[105]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds08[105]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1129
namespace Joint104.Literal.AngularCompletion.Entry1129
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ322P13D20B0.xs ++ BasisJ322P13D20B32.xs ++ BasisJ322P13D20B64.xs ++ BasisJ322P13D20B96.xs ++ BasisJ322P13D20B128.xs ++ BasisJ322P13D20B160.xs ++ BasisJ322P13D20B192.xs ++ BasisJ322P13D20B224.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ322P13D20B0.proved BasisJ322P13D20B32.proved) BasisJ322P13D20B64.proved) BasisJ322P13D20B96.proved) BasisJ322P13D20B128.proved) BasisJ322P13D20B160.proved) BasisJ322P13D20B192.proved) BasisJ322P13D20B224.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1129

namespace Joint104.Literal.AngularCompletion.Entry1129
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(83872192296585208, 867554022269992)]
def process := scan 0 225 57 points grid322.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1129

namespace Joint104.Literal.AngularCompletion.Entry1129
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid322.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots322,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid322.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1129
namespace Joint104.Literal.AngularCompletion.Entry1129
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries08 bounds08 105 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1129

namespace Joint104.Literal.AngularCompletion.Entry1130
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries08[106]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds08[106]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1130
namespace Joint104.Literal.AngularCompletion.Entry1130
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ322P9D1B0.xs ++ BasisJ322P9D1B32.xs ++ BasisJ322P9D1B64.xs ++ BasisJ322P9D1B96.xs ++ BasisJ322P9D1B128.xs ++ BasisJ322P9D1B160.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ322P9D1B0.proved BasisJ322P9D1B32.proved) BasisJ322P9D1B64.proved) BasisJ322P9D1B96.proved) BasisJ322P9D1B128.proved) BasisJ322P9D1B160.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1130

namespace Joint104.Literal.AngularCompletion.Entry1130
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(40709865139641080, 715904692316788)]
def process := scan 0 222 56 points grid322.pick
def shifts := List.range 1
theorem both : degree 0 points = 222 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 222 := both.1
theorem last : terminal angle 222 56 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1130

namespace Joint104.Literal.AngularCompletion.Entry1130
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid322.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots322,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid322.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1130
namespace Joint104.Literal.AngularCompletion.Entry1130
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries08 bounds08 106 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1130

namespace Joint104.Literal.AngularCompletion.Entry1131
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries08[107]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds08[107]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1131
namespace Joint104.Literal.AngularCompletion.Entry1131
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ322P5D2B0.xs ++ BasisJ322P5D2B32.xs ++ BasisJ322P5D2B64.xs ++ BasisJ322P5D2B96.xs ++ BasisJ322P5D2B128.xs ++ BasisJ322P5D2B160.xs ++ BasisJ322P5D2B192.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ322P5D2B0.proved BasisJ322P5D2B32.proved) BasisJ322P5D2B64.proved) BasisJ322P5D2B96.proved) BasisJ322P5D2B128.proved) BasisJ322P5D2B160.proved) BasisJ322P5D2B192.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1131

namespace Joint104.Literal.AngularCompletion.Entry1131
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(94975186080302424, 1280233307754849)]
def process := scan 0 224 57 points grid322.pick
def shifts := List.range 1
theorem both : degree 0 points = 224 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 224 := both.1
theorem last : terminal angle 224 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1131

namespace Joint104.Literal.AngularCompletion.Entry1131
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid322.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots322,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid322.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1131
namespace Joint104.Literal.AngularCompletion.Entry1131
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries08 bounds08 107 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1131

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1128 : Run Joint104.Angular.Entries08 Angular.bounds08 104 4 :=
  (chain (chain (one Entry1128.correct) (one Entry1129.correct)) (chain (one Entry1130.correct) (one Entry1131.correct)))
#print axioms run1128
end Joint104.Literal.AngularCompletion
