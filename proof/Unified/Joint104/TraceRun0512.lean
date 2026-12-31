import Unified.Joint104.Knots280
import Unified.Joint104.Ranges04
import Unified.Joint104.ScanBasisJ280P13D20At0
import Unified.Joint104.ScanBasisJ280P9D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry512
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries04[0]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds04[0]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry512
namespace Joint104.Literal.AngularCompletion.Entry512
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280P9D1B0.xs ++ BasisJ280P9D1B32.xs ++ BasisJ280P9D1B64.xs ++ BasisJ280P9D1B96.xs ++ BasisJ280P9D1B128.xs ++ BasisJ280P9D1B160.xs ++ BasisJ280P9D1B192.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280P9D1B0.proved BasisJ280P9D1B32.proved) BasisJ280P9D1B64.proved) BasisJ280P9D1B96.proved) BasisJ280P9D1B128.proved) BasisJ280P9D1B160.proved) BasisJ280P9D1B192.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry512

namespace Joint104.Literal.AngularCompletion.Entry512
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(51836039103158790, 1555586539830862)]
def process := scan 0 222 56 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 222 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 222 := both.1
theorem last : terminal angle 222 56 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry512

namespace Joint104.Literal.AngularCompletion.Entry512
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
end Joint104.Literal.AngularCompletion.Entry512
namespace Joint104.Literal.AngularCompletion.Entry512
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries04 bounds04 0 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry512

namespace Joint104.Literal.AngularCompletion.Entry513
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries04[1]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds04[1]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry513
namespace Joint104.Literal.AngularCompletion.Entry513
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280P13D20B0.xs ++ BasisJ280P13D20B32.xs ++ BasisJ280P13D20B64.xs ++ BasisJ280P13D20B96.xs ++ BasisJ280P13D20B128.xs ++ BasisJ280P13D20B160.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280P13D20B0.proved BasisJ280P13D20B32.proved) BasisJ280P13D20B64.proved) BasisJ280P13D20B96.proved) BasisJ280P13D20B128.proved) BasisJ280P13D20B160.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry513

namespace Joint104.Literal.AngularCompletion.Entry513
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(97454262888089678, 1253101411522842)]
def process := scan 0 224 57 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 224 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 224 := both.1
theorem last : terminal angle 224 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry513

namespace Joint104.Literal.AngularCompletion.Entry513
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
end Joint104.Literal.AngularCompletion.Entry513
namespace Joint104.Literal.AngularCompletion.Entry513
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries04 bounds04 1 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry513

namespace Joint104.Literal.AngularCompletion.Entry514
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries04[2]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds04[2]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry514
namespace Joint104.Literal.AngularCompletion.Entry514
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280P13D20B0.xs ++ BasisJ280P13D20B32.xs ++ BasisJ280P13D20B64.xs ++ BasisJ280P13D20B96.xs ++ BasisJ280P13D20B128.xs ++ BasisJ280P13D20B160.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280P13D20B0.proved BasisJ280P13D20B32.proved) BasisJ280P13D20B64.proved) BasisJ280P13D20B96.proved) BasisJ280P13D20B128.proved) BasisJ280P13D20B160.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry514

namespace Joint104.Literal.AngularCompletion.Entry514
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(77963407558977905, 384916658977480)]
def process := scan 0 223 57 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 223 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 223 := both.1
theorem last : terminal angle 223 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry514

namespace Joint104.Literal.AngularCompletion.Entry514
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
end Joint104.Literal.AngularCompletion.Entry514
namespace Joint104.Literal.AngularCompletion.Entry514
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries04 bounds04 2 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry514

namespace Joint104.Literal.AngularCompletion.Entry515
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries04[3]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds04[3]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry515
namespace Joint104.Literal.AngularCompletion.Entry515
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ280P13D20B0.xs ++ BasisJ280P13D20B32.xs ++ BasisJ280P13D20B64.xs ++ BasisJ280P13D20B96.xs ++ BasisJ280P13D20B128.xs ++ BasisJ280P13D20B160.xs ++ BasisJ280P13D20B192.xs ++ BasisJ280P13D20B224.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ280P13D20B0.proved BasisJ280P13D20B32.proved) BasisJ280P13D20B64.proved) BasisJ280P13D20B96.proved) BasisJ280P13D20B128.proved) BasisJ280P13D20B160.proved) BasisJ280P13D20B192.proved) BasisJ280P13D20B224.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry515

namespace Joint104.Literal.AngularCompletion.Entry515
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(82836124273454215, 646510440357941)]
def process := scan 0 225 57 points grid280.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry515

namespace Joint104.Literal.AngularCompletion.Entry515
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
end Joint104.Literal.AngularCompletion.Entry515
namespace Joint104.Literal.AngularCompletion.Entry515
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries04 bounds04 3 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry515

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run512 : Run Joint104.Angular.Entries04 Angular.bounds04 0 4 :=
  (chain (chain (one Entry512.correct) (one Entry513.correct)) (chain (one Entry514.correct) (one Entry515.correct)))
#print axioms run512
end Joint104.Literal.AngularCompletion
