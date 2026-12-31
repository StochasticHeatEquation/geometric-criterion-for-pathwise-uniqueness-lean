import Unified.Joint104.Knots340
import Unified.Joint104.Ranges10
import Unified.Joint104.ScanBasisJ340N11D20At0
import Unified.Joint104.ScanBasisJ340P13D20At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1388
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[108]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[108]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1388
namespace Joint104.Literal.AngularCompletion.Entry1388
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340N11D20B0.xs ++ BasisJ340N11D20B32.xs ++ BasisJ340N11D20B64.xs ++ BasisJ340N11D20B96.xs ++ BasisJ340N11D20B128.xs ++ BasisJ340N11D20B160.xs ++ BasisJ340N11D20B192.xs ++ BasisJ340N11D20B224.xs ++ BasisJ340N11D20B256.xs ++ BasisJ340N11D20B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340N11D20B0.proved BasisJ340N11D20B32.proved) BasisJ340N11D20B64.proved) BasisJ340N11D20B96.proved) BasisJ340N11D20B128.proved) BasisJ340N11D20B160.proved) BasisJ340N11D20B192.proved) BasisJ340N11D20B224.proved) BasisJ340N11D20B256.proved) BasisJ340N11D20B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1388

namespace Joint104.Literal.AngularCompletion.Entry1388
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(130761193781262271, 5996606625170426)]
def process := scan 0 225 57 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1388

namespace Joint104.Literal.AngularCompletion.Entry1388
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid340.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots340,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid340.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1388
namespace Joint104.Literal.AngularCompletion.Entry1388
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 108 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1388

namespace Joint104.Literal.AngularCompletion.Entry1389
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[109]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[109]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1389
namespace Joint104.Literal.AngularCompletion.Entry1389
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340N11D20B0.xs ++ BasisJ340N11D20B32.xs ++ BasisJ340N11D20B64.xs ++ BasisJ340N11D20B96.xs ++ BasisJ340N11D20B128.xs ++ BasisJ340N11D20B160.xs ++ BasisJ340N11D20B192.xs ++ BasisJ340N11D20B224.xs ++ BasisJ340N11D20B256.xs ++ BasisJ340N11D20B288.xs ++ BasisJ340N11D20B320.xs ++ BasisJ340N11D20B352.xs ++ BasisJ340N11D20B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340N11D20B0.proved BasisJ340N11D20B32.proved) BasisJ340N11D20B64.proved) BasisJ340N11D20B96.proved) BasisJ340N11D20B128.proved) BasisJ340N11D20B160.proved) BasisJ340N11D20B192.proved) BasisJ340N11D20B224.proved) BasisJ340N11D20B256.proved) BasisJ340N11D20B288.proved) BasisJ340N11D20B320.proved) BasisJ340N11D20B352.proved) BasisJ340N11D20B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1389

namespace Joint104.Literal.AngularCompletion.Entry1389
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(27786812081735307, 2457191015661030)]
def process := scan 0 228 55 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1389

namespace Joint104.Literal.AngularCompletion.Entry1389
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid340.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots340,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid340.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1389
namespace Joint104.Literal.AngularCompletion.Entry1389
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 109 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1389

namespace Joint104.Literal.AngularCompletion.Entry1390
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[110]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[110]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1390
namespace Joint104.Literal.AngularCompletion.Entry1390
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340P13D20B0.xs ++ BasisJ340P13D20B32.xs ++ BasisJ340P13D20B64.xs ++ BasisJ340P13D20B96.xs ++ BasisJ340P13D20B128.xs ++ BasisJ340P13D20B160.xs ++ BasisJ340P13D20B192.xs ++ BasisJ340P13D20B224.xs ++ BasisJ340P13D20B256.xs ++ BasisJ340P13D20B288.xs ++ BasisJ340P13D20B320.xs ++ BasisJ340P13D20B352.xs ++ BasisJ340P13D20B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340P13D20B0.proved BasisJ340P13D20B32.proved) BasisJ340P13D20B64.proved) BasisJ340P13D20B96.proved) BasisJ340P13D20B128.proved) BasisJ340P13D20B160.proved) BasisJ340P13D20B192.proved) BasisJ340P13D20B224.proved) BasisJ340P13D20B256.proved) BasisJ340P13D20B288.proved) BasisJ340P13D20B320.proved) BasisJ340P13D20B352.proved) BasisJ340P13D20B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1390

namespace Joint104.Literal.AngularCompletion.Entry1390
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(11636224670961146, 2778559831719140)]
def process := scan 0 228 54 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1390

namespace Joint104.Literal.AngularCompletion.Entry1390
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid340.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots340,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid340.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1390
namespace Joint104.Literal.AngularCompletion.Entry1390
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 110 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1390

namespace Joint104.Literal.AngularCompletion.Entry1391
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[111]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[111]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1391
namespace Joint104.Literal.AngularCompletion.Entry1391
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340N11D20B0.xs ++ BasisJ340N11D20B32.xs ++ BasisJ340N11D20B64.xs ++ BasisJ340N11D20B96.xs ++ BasisJ340N11D20B128.xs ++ BasisJ340N11D20B160.xs ++ BasisJ340N11D20B192.xs ++ BasisJ340N11D20B224.xs ++ BasisJ340N11D20B256.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340N11D20B0.proved BasisJ340N11D20B32.proved) BasisJ340N11D20B64.proved) BasisJ340N11D20B96.proved) BasisJ340N11D20B128.proved) BasisJ340N11D20B160.proved) BasisJ340N11D20B192.proved) BasisJ340N11D20B224.proved) BasisJ340N11D20B256.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1391

namespace Joint104.Literal.AngularCompletion.Entry1391
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(130761340413202260, 4691483023885092)]
def process := scan 0 225 57 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1391

namespace Joint104.Literal.AngularCompletion.Entry1391
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid340.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots340,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid340.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1391
namespace Joint104.Literal.AngularCompletion.Entry1391
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 111 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1391

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1388 : Run Joint104.Angular.Entries10 Angular.bounds10 108 4 :=
  (chain (chain (one Entry1388.correct) (one Entry1389.correct)) (chain (one Entry1390.correct) (one Entry1391.correct)))
#print axioms run1388
end Joint104.Literal.AngularCompletion
