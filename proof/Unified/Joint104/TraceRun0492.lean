import Unified.Joint104.Knots280
import Unified.Joint104.Ranges03
import Unified.Joint104.ScanBasisJ280N19D20At0
import Unified.Joint104.ScanBasisJ280P13D20At0
import Unified.Joint104.ScanBasisJ280P5D2At0
import Unified.Joint104.ScanBasisJ280P9D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry492
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[108]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[108]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry492
namespace Joint104.Literal.AngularCompletion.Entry492
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280P13D20B0.xs ++ BasisJ280P13D20B32.xs ++ BasisJ280P13D20B64.xs ++ BasisJ280P13D20B96.xs ++ BasisJ280P13D20B128.xs ++ BasisJ280P13D20B160.xs ++ BasisJ280P13D20B192.xs ++ BasisJ280P13D20B224.xs ++ BasisJ280P13D20B256.xs ++ BasisJ280P13D20B288.xs ++ BasisJ280P13D20B320.xs ++ BasisJ280P13D20B352.xs ++ BasisJ280P13D20B384.xs ++ BasisJ280P13D20B416.xs ++ BasisJ280P13D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280P13D20B0.proved BasisJ280P13D20B32.proved) BasisJ280P13D20B64.proved) BasisJ280P13D20B96.proved) BasisJ280P13D20B128.proved) BasisJ280P13D20B160.proved) BasisJ280P13D20B192.proved) BasisJ280P13D20B224.proved) BasisJ280P13D20B256.proved) BasisJ280P13D20B288.proved) BasisJ280P13D20B320.proved) BasisJ280P13D20B352.proved) BasisJ280P13D20B384.proved) BasisJ280P13D20B416.proved) BasisJ280P13D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry492

namespace Joint104.Literal.AngularCompletion.Entry492
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(125561583684443893, 3270671400429176)]
def process := scan 0 226 57 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry492

namespace Joint104.Literal.AngularCompletion.Entry492
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid280.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots280,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid280.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry492
namespace Joint104.Literal.AngularCompletion.Entry492
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 108 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry492

namespace Joint104.Literal.AngularCompletion.Entry493
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[109]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[109]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry493
namespace Joint104.Literal.AngularCompletion.Entry493
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280P5D2B0.xs ++ BasisJ280P5D2B32.xs ++ BasisJ280P5D2B64.xs ++ BasisJ280P5D2B96.xs ++ BasisJ280P5D2B128.xs ++ BasisJ280P5D2B160.xs ++ BasisJ280P5D2B192.xs ++ BasisJ280P5D2B224.xs ++ BasisJ280P5D2B256.xs ++ BasisJ280P5D2B288.xs ++ BasisJ280P5D2B320.xs ++ BasisJ280P5D2B352.xs ++ BasisJ280P5D2B384.xs ++ BasisJ280P5D2B416.xs ++ BasisJ280P5D2B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280P5D2B0.proved BasisJ280P5D2B32.proved) BasisJ280P5D2B64.proved) BasisJ280P5D2B96.proved) BasisJ280P5D2B128.proved) BasisJ280P5D2B160.proved) BasisJ280P5D2B192.proved) BasisJ280P5D2B224.proved) BasisJ280P5D2B256.proved) BasisJ280P5D2B288.proved) BasisJ280P5D2B320.proved) BasisJ280P5D2B352.proved) BasisJ280P5D2B384.proved) BasisJ280P5D2B416.proved) BasisJ280P5D2B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry493

namespace Joint104.Literal.AngularCompletion.Entry493
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(123750570208885485, 2870944438090181)]
def process := scan 0 226 57 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry493

namespace Joint104.Literal.AngularCompletion.Entry493
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid280.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots280,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid280.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry493
namespace Joint104.Literal.AngularCompletion.Entry493
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 109 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry493

namespace Joint104.Literal.AngularCompletion.Entry494
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[110]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[110]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry494
namespace Joint104.Literal.AngularCompletion.Entry494
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280P9D1B0.xs ++ BasisJ280P9D1B32.xs ++ BasisJ280P9D1B64.xs ++ BasisJ280P9D1B96.xs ++ BasisJ280P9D1B128.xs ++ BasisJ280P9D1B160.xs ++ BasisJ280P9D1B192.xs ++ BasisJ280P9D1B224.xs ++ BasisJ280P9D1B256.xs ++ BasisJ280P9D1B288.xs ++ BasisJ280P9D1B320.xs ++ BasisJ280P9D1B352.xs ++ BasisJ280P9D1B384.xs ++ BasisJ280P9D1B416.xs ++ BasisJ280P9D1B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280P9D1B0.proved BasisJ280P9D1B32.proved) BasisJ280P9D1B64.proved) BasisJ280P9D1B96.proved) BasisJ280P9D1B128.proved) BasisJ280P9D1B160.proved) BasisJ280P9D1B192.proved) BasisJ280P9D1B224.proved) BasisJ280P9D1B256.proved) BasisJ280P9D1B288.proved) BasisJ280P9D1B320.proved) BasisJ280P9D1B352.proved) BasisJ280P9D1B384.proved) BasisJ280P9D1B416.proved) BasisJ280P9D1B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry494

namespace Joint104.Literal.AngularCompletion.Entry494
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(118224513279282716, 2046185845351792)]
def process := scan 0 226 57 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry494

namespace Joint104.Literal.AngularCompletion.Entry494
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid280.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots280,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid280.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry494
namespace Joint104.Literal.AngularCompletion.Entry494
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 110 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry494

namespace Joint104.Literal.AngularCompletion.Entry495
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[111]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[111]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry495
namespace Joint104.Literal.AngularCompletion.Entry495
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280N19D20B0.xs ++ BasisJ280N19D20B32.xs ++ BasisJ280N19D20B64.xs ++ BasisJ280N19D20B96.xs ++ BasisJ280N19D20B128.xs ++ BasisJ280N19D20B160.xs ++ BasisJ280N19D20B192.xs ++ BasisJ280N19D20B224.xs ++ BasisJ280N19D20B256.xs ++ BasisJ280N19D20B288.xs ++ BasisJ280N19D20B320.xs ++ BasisJ280N19D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280N19D20B0.proved BasisJ280N19D20B32.proved) BasisJ280N19D20B64.proved) BasisJ280N19D20B96.proved) BasisJ280N19D20B128.proved) BasisJ280N19D20B160.proved) BasisJ280N19D20B192.proved) BasisJ280N19D20B224.proved) BasisJ280N19D20B256.proved) BasisJ280N19D20B288.proved) BasisJ280N19D20B320.proved) BasisJ280N19D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry495

namespace Joint104.Literal.AngularCompletion.Entry495
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(93555147278111213, 220938806518418)]
def process := scan 0 228 57 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry495

namespace Joint104.Literal.AngularCompletion.Entry495
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid280.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots280,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid280.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry495
namespace Joint104.Literal.AngularCompletion.Entry495
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 111 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry495

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run492 : Run Joint104.Angular.Entries03 Angular.bounds03 108 4 :=
  (chain (chain (one Entry492.correct) (one Entry493.correct)) (chain (one Entry494.correct) (one Entry495.correct)))
#print axioms run492
end Joint104.Literal.AngularCompletion
