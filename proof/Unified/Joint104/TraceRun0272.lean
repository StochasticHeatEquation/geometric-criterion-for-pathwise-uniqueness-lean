import Unified.Joint104.Knots240
import Unified.Joint104.Ranges02
import Unified.Joint104.ScanBasisJ240N11D20At0
import Unified.Joint104.ScanBasisJ240P13D20At0
import Unified.Joint104.ScanBasisJ240P5D2At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry272
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries02[16]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds02[16]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry272
namespace Joint104.Literal.AngularCompletion.Entry272
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240P13D20B0.xs ++ BasisJ240P13D20B32.xs ++ BasisJ240P13D20B64.xs ++ BasisJ240P13D20B96.xs ++ BasisJ240P13D20B128.xs ++ BasisJ240P13D20B160.xs ++ BasisJ240P13D20B192.xs ++ BasisJ240P13D20B224.xs ++ BasisJ240P13D20B256.xs ++ BasisJ240P13D20B288.xs ++ BasisJ240P13D20B320.xs ++ BasisJ240P13D20B352.xs ++ BasisJ240P13D20B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240P13D20B0.proved BasisJ240P13D20B32.proved) BasisJ240P13D20B64.proved) BasisJ240P13D20B96.proved) BasisJ240P13D20B128.proved) BasisJ240P13D20B160.proved) BasisJ240P13D20B192.proved) BasisJ240P13D20B224.proved) BasisJ240P13D20B256.proved) BasisJ240P13D20B288.proved) BasisJ240P13D20B320.proved) BasisJ240P13D20B352.proved) BasisJ240P13D20B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry272

namespace Joint104.Literal.AngularCompletion.Entry272
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(6682681387028970, 2421636443661386)]
def process := scan 0 229 53 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 53 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry272

namespace Joint104.Literal.AngularCompletion.Entry272
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid240.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots240,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid240.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry272
namespace Joint104.Literal.AngularCompletion.Entry272
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries02 bounds02 16 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry272

namespace Joint104.Literal.AngularCompletion.Entry273
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries02[17]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds02[17]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry273
namespace Joint104.Literal.AngularCompletion.Entry273
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240N11D20B0.xs ++ BasisJ240N11D20B32.xs ++ BasisJ240N11D20B64.xs ++ BasisJ240N11D20B96.xs ++ BasisJ240N11D20B128.xs ++ BasisJ240N11D20B160.xs ++ BasisJ240N11D20B192.xs ++ BasisJ240N11D20B224.xs ++ BasisJ240N11D20B256.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240N11D20B0.proved BasisJ240N11D20B32.proved) BasisJ240N11D20B64.proved) BasisJ240N11D20B96.proved) BasisJ240N11D20B128.proved) BasisJ240N11D20B160.proved) BasisJ240N11D20B192.proved) BasisJ240N11D20B224.proved) BasisJ240N11D20B256.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry273

namespace Joint104.Literal.AngularCompletion.Entry273
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(137198671104041576, 4893236704021783)]
def process := scan 0 225 57 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry273

namespace Joint104.Literal.AngularCompletion.Entry273
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid240.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots240,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid240.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry273
namespace Joint104.Literal.AngularCompletion.Entry273
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries02 bounds02 17 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry273

namespace Joint104.Literal.AngularCompletion.Entry274
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries02[18]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds02[18]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry274
namespace Joint104.Literal.AngularCompletion.Entry274
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240P13D20B0.xs ++ BasisJ240P13D20B32.xs ++ BasisJ240P13D20B64.xs ++ BasisJ240P13D20B96.xs ++ BasisJ240P13D20B128.xs ++ BasisJ240P13D20B160.xs ++ BasisJ240P13D20B192.xs ++ BasisJ240P13D20B224.xs ++ BasisJ240P13D20B256.xs ++ BasisJ240P13D20B288.xs ++ BasisJ240P13D20B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240P13D20B0.proved BasisJ240P13D20B32.proved) BasisJ240P13D20B64.proved) BasisJ240P13D20B96.proved) BasisJ240P13D20B128.proved) BasisJ240P13D20B160.proved) BasisJ240P13D20B192.proved) BasisJ240P13D20B224.proved) BasisJ240P13D20B256.proved) BasisJ240P13D20B288.proved) BasisJ240P13D20B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry274

namespace Joint104.Literal.AngularCompletion.Entry274
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(22365548138070074, 1058236138381334)]
def process := scan 0 227 55 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry274

namespace Joint104.Literal.AngularCompletion.Entry274
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid240.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots240,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid240.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry274
namespace Joint104.Literal.AngularCompletion.Entry274
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries02 bounds02 18 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry274

namespace Joint104.Literal.AngularCompletion.Entry275
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries02[19]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds02[19]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry275
namespace Joint104.Literal.AngularCompletion.Entry275
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240P5D2B0.xs ++ BasisJ240P5D2B32.xs ++ BasisJ240P5D2B64.xs ++ BasisJ240P5D2B96.xs ++ BasisJ240P5D2B128.xs ++ BasisJ240P5D2B160.xs ++ BasisJ240P5D2B192.xs ++ BasisJ240P5D2B224.xs ++ BasisJ240P5D2B256.xs ++ BasisJ240P5D2B288.xs ++ BasisJ240P5D2B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240P5D2B0.proved BasisJ240P5D2B32.proved) BasisJ240P5D2B64.proved) BasisJ240P5D2B96.proved) BasisJ240P5D2B128.proved) BasisJ240P5D2B160.proved) BasisJ240P5D2B192.proved) BasisJ240P5D2B224.proved) BasisJ240P5D2B256.proved) BasisJ240P5D2B288.proved) BasisJ240P5D2B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry275

namespace Joint104.Literal.AngularCompletion.Entry275
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(15347122112590834, 3853937143007999)]
def process := scan 0 227 54 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry275

namespace Joint104.Literal.AngularCompletion.Entry275
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid240.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots240,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid240.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry275
namespace Joint104.Literal.AngularCompletion.Entry275
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries02 bounds02 19 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry275

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run272 : Run Joint104.Angular.Entries02 Angular.bounds02 16 4 :=
  (chain (chain (one Entry272.correct) (one Entry273.correct)) (chain (one Entry274.correct) (one Entry275.correct)))
#print axioms run272
end Joint104.Literal.AngularCompletion
