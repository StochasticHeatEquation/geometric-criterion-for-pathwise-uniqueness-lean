import Unified.Joint104.Knots334
import Unified.Joint104.Ranges09
import Unified.Joint104.ScanBasisJ334P13D20At0
import Unified.Joint104.ScanBasisJ334P5D2At0
import Unified.Joint104.ScanBasisJ334P9D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1272
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries09[120]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds09[120]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1272
namespace Joint104.Literal.AngularCompletion.Entry1272
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ334P13D20B0.xs ++ BasisJ334P13D20B32.xs ++ BasisJ334P13D20B64.xs ++ BasisJ334P13D20B96.xs ++ BasisJ334P13D20B128.xs ++ BasisJ334P13D20B160.xs ++ BasisJ334P13D20B192.xs ++ BasisJ334P13D20B224.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ334P13D20B0.proved BasisJ334P13D20B32.proved) BasisJ334P13D20B64.proved) BasisJ334P13D20B96.proved) BasisJ334P13D20B128.proved) BasisJ334P13D20B160.proved) BasisJ334P13D20B192.proved) BasisJ334P13D20B224.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1272

namespace Joint104.Literal.AngularCompletion.Entry1272
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(84158485376014194, 930920336796883)]
def process := scan 0 225 57 points grid334.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1272

namespace Joint104.Literal.AngularCompletion.Entry1272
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
end Joint104.Literal.AngularCompletion.Entry1272
namespace Joint104.Literal.AngularCompletion.Entry1272
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries09 bounds09 120 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1272

namespace Joint104.Literal.AngularCompletion.Entry1273
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries09[121]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds09[121]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1273
namespace Joint104.Literal.AngularCompletion.Entry1273
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ334P9D1B0.xs ++ BasisJ334P9D1B32.xs ++ BasisJ334P9D1B64.xs ++ BasisJ334P9D1B96.xs ++ BasisJ334P9D1B128.xs ++ BasisJ334P9D1B160.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ334P9D1B0.proved BasisJ334P9D1B32.proved) BasisJ334P9D1B64.proved) BasisJ334P9D1B96.proved) BasisJ334P9D1B128.proved) BasisJ334P9D1B160.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1273

namespace Joint104.Literal.AngularCompletion.Entry1273
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(41295716906840293, 807665600203740)]
def process := scan 0 222 56 points grid334.pick
def shifts := List.range 1
theorem both : degree 0 points = 222 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 222 := both.1
theorem last : terminal angle 222 56 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1273

namespace Joint104.Literal.AngularCompletion.Entry1273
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
end Joint104.Literal.AngularCompletion.Entry1273
namespace Joint104.Literal.AngularCompletion.Entry1273
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries09 bounds09 121 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1273

namespace Joint104.Literal.AngularCompletion.Entry1274
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries09[122]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds09[122]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1274
namespace Joint104.Literal.AngularCompletion.Entry1274
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ334P5D2B0.xs ++ BasisJ334P5D2B32.xs ++ BasisJ334P5D2B64.xs ++ BasisJ334P5D2B96.xs ++ BasisJ334P5D2B128.xs ++ BasisJ334P5D2B160.xs ++ BasisJ334P5D2B192.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ334P5D2B0.proved BasisJ334P5D2B32.proved) BasisJ334P5D2B64.proved) BasisJ334P5D2B96.proved) BasisJ334P5D2B128.proved) BasisJ334P5D2B160.proved) BasisJ334P5D2B192.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1274

namespace Joint104.Literal.AngularCompletion.Entry1274
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(95788264790905120, 1384112585402556)]
def process := scan 0 224 57 points grid334.pick
def shifts := List.range 1
theorem both : degree 0 points = 224 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 224 := both.1
theorem last : terminal angle 224 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1274

namespace Joint104.Literal.AngularCompletion.Entry1274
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
end Joint104.Literal.AngularCompletion.Entry1274
namespace Joint104.Literal.AngularCompletion.Entry1274
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries09 bounds09 122 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1274

namespace Joint104.Literal.AngularCompletion.Entry1275
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries09[123]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds09[123]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1275
namespace Joint104.Literal.AngularCompletion.Entry1275
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ334P9D1B0.xs ++ BasisJ334P9D1B32.xs ++ BasisJ334P9D1B64.xs ++ BasisJ334P9D1B96.xs ++ BasisJ334P9D1B128.xs ++ BasisJ334P9D1B160.xs ++ BasisJ334P9D1B192.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ334P9D1B0.proved BasisJ334P9D1B32.proved) BasisJ334P9D1B64.proved) BasisJ334P9D1B96.proved) BasisJ334P9D1B128.proved) BasisJ334P9D1B160.proved) BasisJ334P9D1B192.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1275

namespace Joint104.Literal.AngularCompletion.Entry1275
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(87209493248913018, 1035442610501737)]
def process := scan 0 223 57 points grid334.pick
def shifts := List.range 1
theorem both : degree 0 points = 223 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 223 := both.1
theorem last : terminal angle 223 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1275

namespace Joint104.Literal.AngularCompletion.Entry1275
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
end Joint104.Literal.AngularCompletion.Entry1275
namespace Joint104.Literal.AngularCompletion.Entry1275
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries09 bounds09 123 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1275

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1272 : Run Joint104.Angular.Entries09 Angular.bounds09 120 4 :=
  (chain (chain (one Entry1272.correct) (one Entry1273.correct)) (chain (one Entry1274.correct) (one Entry1275.correct)))
#print axioms run1272
end Joint104.Literal.AngularCompletion
