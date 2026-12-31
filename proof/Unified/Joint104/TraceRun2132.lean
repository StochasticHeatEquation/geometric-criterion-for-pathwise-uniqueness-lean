import Unified.Joint104.Knots435
import Unified.Joint104.Ranges16
import Unified.Joint104.ScanBasisJ435N11D20At0
import Unified.Joint104.ScanBasisJ435N19D20At0
import Unified.Joint104.ScanBasisJ435P13D20At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry2132
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries16[84]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds16[84]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2132
namespace Joint104.Literal.AngularCompletion.Entry2132
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ435N19D20B0.xs ++ BasisJ435N19D20B32.xs ++ BasisJ435N19D20B64.xs ++ BasisJ435N19D20B96.xs ++ BasisJ435N19D20B128.xs ++ BasisJ435N19D20B160.xs ++ BasisJ435N19D20B192.xs ++ BasisJ435N19D20B224.xs ++ BasisJ435N19D20B256.xs ++ BasisJ435N19D20B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ435N19D20B0.proved BasisJ435N19D20B32.proved) BasisJ435N19D20B64.proved) BasisJ435N19D20B96.proved) BasisJ435N19D20B128.proved) BasisJ435N19D20B160.proved) BasisJ435N19D20B192.proved) BasisJ435N19D20B224.proved) BasisJ435N19D20B256.proved) BasisJ435N19D20B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2132

namespace Joint104.Literal.AngularCompletion.Entry2132
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(72656534173051932, 222342209848058)]
def process := scan 0 228 57 points grid435.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2132

namespace Joint104.Literal.AngularCompletion.Entry2132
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
end Joint104.Literal.AngularCompletion.Entry2132
namespace Joint104.Literal.AngularCompletion.Entry2132
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries16 bounds16 84 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2132

namespace Joint104.Literal.AngularCompletion.Entry2133
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries16[85]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds16[85]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2133
namespace Joint104.Literal.AngularCompletion.Entry2133
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ435N19D20B0.xs ++ BasisJ435N19D20B32.xs ++ BasisJ435N19D20B64.xs ++ BasisJ435N19D20B96.xs ++ BasisJ435N19D20B128.xs ++ BasisJ435N19D20B160.xs ++ BasisJ435N19D20B192.xs ++ BasisJ435N19D20B224.xs ++ BasisJ435N19D20B256.xs ++ BasisJ435N19D20B288.xs ++ BasisJ435N19D20B320.xs ++ BasisJ435N19D20B352.xs ++ BasisJ435N19D20B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ435N19D20B0.proved BasisJ435N19D20B32.proved) BasisJ435N19D20B64.proved) BasisJ435N19D20B96.proved) BasisJ435N19D20B128.proved) BasisJ435N19D20B160.proved) BasisJ435N19D20B192.proved) BasisJ435N19D20B224.proved) BasisJ435N19D20B256.proved) BasisJ435N19D20B288.proved) BasisJ435N19D20B320.proved) BasisJ435N19D20B352.proved) BasisJ435N19D20B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2133

namespace Joint104.Literal.AngularCompletion.Entry2133
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(123516368269974552, 1242701730174039)]
def process := scan 0 228 57 points grid435.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2133

namespace Joint104.Literal.AngularCompletion.Entry2133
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
end Joint104.Literal.AngularCompletion.Entry2133
namespace Joint104.Literal.AngularCompletion.Entry2133
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries16 bounds16 85 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2133

namespace Joint104.Literal.AngularCompletion.Entry2134
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries16[86]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds16[86]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2134
namespace Joint104.Literal.AngularCompletion.Entry2134
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ435N11D20B0.xs ++ BasisJ435N11D20B32.xs ++ BasisJ435N11D20B64.xs ++ BasisJ435N11D20B96.xs ++ BasisJ435N11D20B128.xs ++ BasisJ435N11D20B160.xs ++ BasisJ435N11D20B192.xs ++ BasisJ435N11D20B224.xs ++ BasisJ435N11D20B256.xs ++ BasisJ435N11D20B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ435N11D20B0.proved BasisJ435N11D20B32.proved) BasisJ435N11D20B64.proved) BasisJ435N11D20B96.proved) BasisJ435N11D20B128.proved) BasisJ435N11D20B160.proved) BasisJ435N11D20B192.proved) BasisJ435N11D20B224.proved) BasisJ435N11D20B256.proved) BasisJ435N11D20B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2134

namespace Joint104.Literal.AngularCompletion.Entry2134
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(125703139934322131, 5681222963921432)]
def process := scan 0 225 57 points grid435.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2134

namespace Joint104.Literal.AngularCompletion.Entry2134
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
end Joint104.Literal.AngularCompletion.Entry2134
namespace Joint104.Literal.AngularCompletion.Entry2134
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries16 bounds16 86 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2134

namespace Joint104.Literal.AngularCompletion.Entry2135
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries16[87]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds16[87]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2135
namespace Joint104.Literal.AngularCompletion.Entry2135
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ435P13D20B0.xs ++ BasisJ435P13D20B32.xs ++ BasisJ435P13D20B64.xs ++ BasisJ435P13D20B96.xs ++ BasisJ435P13D20B128.xs ++ BasisJ435P13D20B160.xs ++ BasisJ435P13D20B192.xs ++ BasisJ435P13D20B224.xs ++ BasisJ435P13D20B256.xs ++ BasisJ435P13D20B288.xs ++ BasisJ435P13D20B320.xs ++ BasisJ435P13D20B352.xs ++ BasisJ435P13D20B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ435P13D20B0.proved BasisJ435P13D20B32.proved) BasisJ435P13D20B64.proved) BasisJ435P13D20B96.proved) BasisJ435P13D20B128.proved) BasisJ435P13D20B160.proved) BasisJ435P13D20B192.proved) BasisJ435P13D20B224.proved) BasisJ435P13D20B256.proved) BasisJ435P13D20B288.proved) BasisJ435P13D20B320.proved) BasisJ435P13D20B352.proved) BasisJ435P13D20B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2135

namespace Joint104.Literal.AngularCompletion.Entry2135
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(21912064737005911, 3209116524837932)]
def process := scan 0 227 55 points grid435.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2135

namespace Joint104.Literal.AngularCompletion.Entry2135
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
end Joint104.Literal.AngularCompletion.Entry2135
namespace Joint104.Literal.AngularCompletion.Entry2135
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries16 bounds16 87 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2135

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run2132 : Run Joint104.Angular.Entries16 Angular.bounds16 84 4 :=
  (chain (chain (one Entry2132.correct) (one Entry2133.correct)) (chain (one Entry2134.correct) (one Entry2135.correct)))
#print axioms run2132
end Joint104.Literal.AngularCompletion
