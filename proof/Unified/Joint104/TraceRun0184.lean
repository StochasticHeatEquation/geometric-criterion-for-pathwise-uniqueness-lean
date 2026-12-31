import Unified.Joint104.Knots180
import Unified.Joint104.Ranges01
import Unified.Joint104.ScanBasisJ180P0D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry184
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[56]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[56]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry184
namespace Joint104.Literal.AngularCompletion.Entry184
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180P0D1B0.xs ++ BasisJ180P0D1B32.xs ++ BasisJ180P0D1B64.xs ++ BasisJ180P0D1B96.xs ++ BasisJ180P0D1B128.xs ++ BasisJ180P0D1B160.xs ++ BasisJ180P0D1B192.xs ++ BasisJ180P0D1B224.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180P0D1B0.proved BasisJ180P0D1B32.proved) BasisJ180P0D1B64.proved) BasisJ180P0D1B96.proved) BasisJ180P0D1B128.proved) BasisJ180P0D1B160.proved) BasisJ180P0D1B192.proved) BasisJ180P0D1B224.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry184

namespace Joint104.Literal.AngularCompletion.Entry184
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(73146665184996206, 130787839714554)]
def process := scan 0 225 57 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry184

namespace Joint104.Literal.AngularCompletion.Entry184
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid180.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots180,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid180.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry184
namespace Joint104.Literal.AngularCompletion.Entry184
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 56 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry184

namespace Joint104.Literal.AngularCompletion.Entry185
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[57]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[57]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry185
namespace Joint104.Literal.AngularCompletion.Entry185
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180P0D1B0.xs ++ BasisJ180P0D1B32.xs ++ BasisJ180P0D1B64.xs ++ BasisJ180P0D1B96.xs ++ BasisJ180P0D1B128.xs ++ BasisJ180P0D1B160.xs ++ BasisJ180P0D1B192.xs ++ BasisJ180P0D1B224.xs ++ BasisJ180P0D1B256.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180P0D1B0.proved BasisJ180P0D1B32.proved) BasisJ180P0D1B64.proved) BasisJ180P0D1B96.proved) BasisJ180P0D1B128.proved) BasisJ180P0D1B160.proved) BasisJ180P0D1B192.proved) BasisJ180P0D1B224.proved) BasisJ180P0D1B256.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry185

namespace Joint104.Literal.AngularCompletion.Entry185
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(83335640808887532, 299446329143502)]
def process := scan 0 225 57 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry185

namespace Joint104.Literal.AngularCompletion.Entry185
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid180.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots180,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid180.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry185
namespace Joint104.Literal.AngularCompletion.Entry185
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 57 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry185

namespace Joint104.Literal.AngularCompletion.Entry186
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[58]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[58]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry186
namespace Joint104.Literal.AngularCompletion.Entry186
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180P0D1B0.xs ++ BasisJ180P0D1B32.xs ++ BasisJ180P0D1B64.xs ++ BasisJ180P0D1B96.xs ++ BasisJ180P0D1B128.xs ++ BasisJ180P0D1B160.xs ++ BasisJ180P0D1B192.xs ++ BasisJ180P0D1B224.xs ++ BasisJ180P0D1B256.xs ++ BasisJ180P0D1B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180P0D1B0.proved BasisJ180P0D1B32.proved) BasisJ180P0D1B64.proved) BasisJ180P0D1B96.proved) BasisJ180P0D1B128.proved) BasisJ180P0D1B160.proved) BasisJ180P0D1B192.proved) BasisJ180P0D1B224.proved) BasisJ180P0D1B256.proved) BasisJ180P0D1B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry186

namespace Joint104.Literal.AngularCompletion.Entry186
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(89455794703415254, 437504773640728)]
def process := scan 0 225 57 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry186

namespace Joint104.Literal.AngularCompletion.Entry186
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid180.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots180,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid180.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry186
namespace Joint104.Literal.AngularCompletion.Entry186
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 58 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry186

namespace Joint104.Literal.AngularCompletion.Entry187
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[59]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[59]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry187
namespace Joint104.Literal.AngularCompletion.Entry187
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180P0D1B0.xs ++ BasisJ180P0D1B32.xs ++ BasisJ180P0D1B64.xs ++ BasisJ180P0D1B96.xs ++ BasisJ180P0D1B128.xs ++ BasisJ180P0D1B160.xs ++ BasisJ180P0D1B192.xs ++ BasisJ180P0D1B224.xs ++ BasisJ180P0D1B256.xs ++ BasisJ180P0D1B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180P0D1B0.proved BasisJ180P0D1B32.proved) BasisJ180P0D1B64.proved) BasisJ180P0D1B96.proved) BasisJ180P0D1B128.proved) BasisJ180P0D1B160.proved) BasisJ180P0D1B192.proved) BasisJ180P0D1B224.proved) BasisJ180P0D1B256.proved) BasisJ180P0D1B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry187

namespace Joint104.Literal.AngularCompletion.Entry187
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(97267070616886812, 684893148023176)]
def process := scan 0 225 57 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry187

namespace Joint104.Literal.AngularCompletion.Entry187
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid180.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots180,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid180.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry187
namespace Joint104.Literal.AngularCompletion.Entry187
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 59 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry187

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run184 : Run Joint104.Angular.Entries01 Angular.bounds01 56 4 :=
  (chain (chain (one Entry184.correct) (one Entry185.correct)) (chain (one Entry186.correct) (one Entry187.correct)))
#print axioms run184
end Joint104.Literal.AngularCompletion
