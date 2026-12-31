import Unified.Joint104.Knots350
import Unified.Joint104.Ranges12
import Unified.Joint104.ScanBasisJ350N11D20At0
import Unified.Joint104.ScanBasisJ350P13D20At0
import Unified.Joint104.ScanBasisJ350P5D2At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1600
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries12[64]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds12[64]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1600
namespace Joint104.Literal.AngularCompletion.Entry1600
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ350N11D20B0.xs ++ BasisJ350N11D20B32.xs ++ BasisJ350N11D20B64.xs ++ BasisJ350N11D20B96.xs ++ BasisJ350N11D20B128.xs ++ BasisJ350N11D20B160.xs ++ BasisJ350N11D20B192.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ350N11D20B0.proved BasisJ350N11D20B32.proved) BasisJ350N11D20B64.proved) BasisJ350N11D20B96.proved) BasisJ350N11D20B128.proved) BasisJ350N11D20B160.proved) BasisJ350N11D20B192.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1600

namespace Joint104.Literal.AngularCompletion.Entry1600
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(104148140483183754, 1895740463593627)]
def process := scan 0 224 57 points grid350.pick
def shifts := List.range 1
theorem both : degree 0 points = 224 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 224 := both.1
theorem last : terminal angle 224 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1600

namespace Joint104.Literal.AngularCompletion.Entry1600
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid350.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots350,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid350.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1600
namespace Joint104.Literal.AngularCompletion.Entry1600
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries12 bounds12 64 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1600

namespace Joint104.Literal.AngularCompletion.Entry1601
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries12[65]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds12[65]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1601
namespace Joint104.Literal.AngularCompletion.Entry1601
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ350P13D20B0.xs ++ BasisJ350P13D20B32.xs ++ BasisJ350P13D20B64.xs ++ BasisJ350P13D20B96.xs ++ BasisJ350P13D20B128.xs ++ BasisJ350P13D20B160.xs ++ BasisJ350P13D20B192.xs ++ BasisJ350P13D20B224.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ350P13D20B0.proved BasisJ350P13D20B32.proved) BasisJ350P13D20B64.proved) BasisJ350P13D20B96.proved) BasisJ350P13D20B128.proved) BasisJ350P13D20B160.proved) BasisJ350P13D20B192.proved) BasisJ350P13D20B224.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1601

namespace Joint104.Literal.AngularCompletion.Entry1601
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(84533763740015006, 1015036380468252)]
def process := scan 0 225 57 points grid350.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1601

namespace Joint104.Literal.AngularCompletion.Entry1601
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid350.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots350,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid350.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1601
namespace Joint104.Literal.AngularCompletion.Entry1601
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries12 bounds12 65 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1601

namespace Joint104.Literal.AngularCompletion.Entry1602
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries12[66]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds12[66]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1602
namespace Joint104.Literal.AngularCompletion.Entry1602
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ350P5D2B0.xs ++ BasisJ350P5D2B32.xs ++ BasisJ350P5D2B64.xs ++ BasisJ350P5D2B96.xs ++ BasisJ350P5D2B128.xs ++ BasisJ350P5D2B160.xs ++ BasisJ350P5D2B192.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ350P5D2B0.proved BasisJ350P5D2B32.proved) BasisJ350P5D2B64.proved) BasisJ350P5D2B96.proved) BasisJ350P5D2B128.proved) BasisJ350P5D2B160.proved) BasisJ350P5D2B192.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1602

namespace Joint104.Literal.AngularCompletion.Entry1602
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(96860371288280494, 1523169961431820)]
def process := scan 0 224 57 points grid350.pick
def shifts := List.range 1
theorem both : degree 0 points = 224 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 224 := both.1
theorem last : terminal angle 224 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1602

namespace Joint104.Literal.AngularCompletion.Entry1602
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid350.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots350,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid350.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1602
namespace Joint104.Literal.AngularCompletion.Entry1602
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries12 bounds12 66 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1602

namespace Joint104.Literal.AngularCompletion.Entry1603
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries12[67]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds12[67]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1603
namespace Joint104.Literal.AngularCompletion.Entry1603
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ350P5D2B0.xs ++ BasisJ350P5D2B32.xs ++ BasisJ350P5D2B64.xs ++ BasisJ350P5D2B96.xs ++ BasisJ350P5D2B128.xs ++ BasisJ350P5D2B160.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ350P5D2B0.proved BasisJ350P5D2B32.proved) BasisJ350P5D2B64.proved) BasisJ350P5D2B96.proved) BasisJ350P5D2B128.proved) BasisJ350P5D2B160.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1603

namespace Joint104.Literal.AngularCompletion.Entry1603
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(96860648993646507, 1181664436243372)]
def process := scan 0 224 57 points grid350.pick
def shifts := List.range 1
theorem both : degree 0 points = 224 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 224 := both.1
theorem last : terminal angle 224 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1603

namespace Joint104.Literal.AngularCompletion.Entry1603
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid350.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots350,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid350.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1603
namespace Joint104.Literal.AngularCompletion.Entry1603
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries12 bounds12 67 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1603

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1600 : Run Joint104.Angular.Entries12 Angular.bounds12 64 4 :=
  (chain (chain (one Entry1600.correct) (one Entry1601.correct)) (chain (one Entry1602.correct) (one Entry1603.correct)))
#print axioms run1600
end Joint104.Literal.AngularCompletion
