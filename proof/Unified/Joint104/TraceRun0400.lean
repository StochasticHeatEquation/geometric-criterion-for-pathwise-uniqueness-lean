import Unified.Joint104.Knots260
import Unified.Joint104.Ranges03
import Unified.Joint104.ScanBasisJ260N11D20At0
import Unified.Joint104.ScanBasisJ260N11D20At1
import Unified.Joint104.ScanBasisJ260N19D20At0
import Unified.Joint104.ScanBasisJ260N19D20At1
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry400
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[16]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[16]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry400
namespace Joint104.Literal.AngularCompletion.Entry400
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ260N19D20B0.xs ++ BasisJ260N19D20B32.xs ++ BasisJ260N19D20B64.xs ++ BasisJ260N19D20B96.xs ++ BasisJ260N19D20B128.xs ++ BasisJ260N19D20B160.xs ++ BasisJ260N19D20B192.xs ++ BasisJ260N19D20B224.xs ++ BasisJ260N19D20B256.xs ++ BasisJ260N19D20B288.xs ++ BasisJ260N19D20B320.xs ++ BasisJ260N19D20B352.xs ++ BasisJ260N19D20B384.xs ++ BasisJ260N19D20B416.xs ++ BasisJ260N19D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ260N19D20B0.proved BasisJ260N19D20B32.proved) BasisJ260N19D20B64.proved) BasisJ260N19D20B96.proved) BasisJ260N19D20B128.proved) BasisJ260N19D20B160.proved) BasisJ260N19D20B192.proved) BasisJ260N19D20B224.proved) BasisJ260N19D20B256.proved) BasisJ260N19D20B288.proved) BasisJ260N19D20B320.proved) BasisJ260N19D20B352.proved) BasisJ260N19D20B384.proved) BasisJ260N19D20B416.proved) BasisJ260N19D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry400

namespace Joint104.Literal.AngularCompletion.Entry400
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(77676250330082891, 286723868385624)]
def process := scan 0 227 57 points grid260.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry400

namespace Joint104.Literal.AngularCompletion.Entry400
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid260.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots260,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid260.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry400
namespace Joint104.Literal.AngularCompletion.Entry400
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 16 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry400

namespace Joint104.Literal.AngularCompletion.Entry401
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[17]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[17]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry401
namespace Joint104.Literal.AngularCompletion.Entry401
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ260N19D20B0.xs ++ BasisJ260N19D20B32.xs ++ BasisJ260N19D20B64.xs ++ BasisJ260N19D20B96.xs ++ BasisJ260N19D20B128.xs ++ BasisJ260N19D20B160.xs ++ BasisJ260N19D20B192.xs ++ BasisJ260N19D20B224.xs ++ BasisJ260N19D20B256.xs ++ BasisJ260N19D20B288.xs ++ BasisJ260N19D20B320.xs ++ BasisJ260N19D20B352.xs ++ BasisJ260N19D20B384.xs ++ BasisJ260N19D20B416.xs ++ BasisJ260N19D20B448.xs ++ BasisJ260N19D20B480.xs ++ BasisJ260N19D20B512.xs ++ BasisJ260N19D20B544.xs ++ BasisJ260N19D20B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ260N19D20B0.proved BasisJ260N19D20B32.proved) BasisJ260N19D20B64.proved) BasisJ260N19D20B96.proved) BasisJ260N19D20B128.proved) BasisJ260N19D20B160.proved) BasisJ260N19D20B192.proved) BasisJ260N19D20B224.proved) BasisJ260N19D20B256.proved) BasisJ260N19D20B288.proved) BasisJ260N19D20B320.proved) BasisJ260N19D20B352.proved) BasisJ260N19D20B384.proved) BasisJ260N19D20B416.proved) BasisJ260N19D20B448.proved) BasisJ260N19D20B480.proved) BasisJ260N19D20B512.proved) BasisJ260N19D20B544.proved) BasisJ260N19D20B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry401

namespace Joint104.Literal.AngularCompletion.Entry401
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(5158246031733580, 100359553199989)]
def process := scan 0 233 53 points grid260.pick
def shifts := List.range 1
theorem both : degree 0 points = 233 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 233 := both.1
theorem last : terminal angle 233 53 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry401

namespace Joint104.Literal.AngularCompletion.Entry401
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid260.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots260,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid260.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry401
namespace Joint104.Literal.AngularCompletion.Entry401
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 17 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry401

namespace Joint104.Literal.AngularCompletion.Entry402
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[18]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[18]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry402
namespace Joint104.Literal.AngularCompletion.Entry402
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ260N11D20B0.xs ++ BasisJ260N11D20B32.xs ++ BasisJ260N11D20B64.xs ++ BasisJ260N11D20B96.xs ++ BasisJ260N11D20B128.xs ++ BasisJ260N11D20B160.xs ++ BasisJ260N11D20B192.xs ++ BasisJ260N11D20B224.xs ++ BasisJ260N11D20B256.xs ++ BasisJ260N11D20B288.xs ++ BasisJ260N11D20B320.xs ++ BasisJ260N11D20B352.xs ++ BasisJ260N11D20B384.xs ++ BasisJ260N11D20B416.xs ++ BasisJ260N11D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ260N11D20B0.proved BasisJ260N11D20B32.proved) BasisJ260N11D20B64.proved) BasisJ260N11D20B96.proved) BasisJ260N11D20B128.proved) BasisJ260N11D20B160.proved) BasisJ260N11D20B192.proved) BasisJ260N11D20B224.proved) BasisJ260N11D20B256.proved) BasisJ260N11D20B288.proved) BasisJ260N11D20B320.proved) BasisJ260N11D20B352.proved) BasisJ260N11D20B384.proved) BasisJ260N11D20B416.proved) BasisJ260N11D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry402

namespace Joint104.Literal.AngularCompletion.Entry402
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(142046019370939164, 5614428149071665)]
def process := scan 0 226 57 points grid260.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry402

namespace Joint104.Literal.AngularCompletion.Entry402
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid260.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots260,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid260.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry402
namespace Joint104.Literal.AngularCompletion.Entry402
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 18 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry402

namespace Joint104.Literal.AngularCompletion.Entry403
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[19]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[19]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry403
namespace Joint104.Literal.AngularCompletion.Entry403
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ260N11D20B0.xs ++ BasisJ260N11D20B32.xs ++ BasisJ260N11D20B64.xs ++ BasisJ260N11D20B96.xs ++ BasisJ260N11D20B128.xs ++ BasisJ260N11D20B160.xs ++ BasisJ260N11D20B192.xs ++ BasisJ260N11D20B224.xs ++ BasisJ260N11D20B256.xs ++ BasisJ260N11D20B288.xs ++ BasisJ260N11D20B320.xs ++ BasisJ260N11D20B352.xs ++ BasisJ260N11D20B384.xs ++ BasisJ260N11D20B416.xs ++ BasisJ260N11D20B448.xs ++ BasisJ260N11D20B480.xs ++ BasisJ260N11D20B512.xs ++ BasisJ260N11D20B544.xs ++ BasisJ260N11D20B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ260N11D20B0.proved BasisJ260N11D20B32.proved) BasisJ260N11D20B64.proved) BasisJ260N11D20B96.proved) BasisJ260N11D20B128.proved) BasisJ260N11D20B160.proved) BasisJ260N11D20B192.proved) BasisJ260N11D20B224.proved) BasisJ260N11D20B256.proved) BasisJ260N11D20B288.proved) BasisJ260N11D20B320.proved) BasisJ260N11D20B352.proved) BasisJ260N11D20B384.proved) BasisJ260N11D20B416.proved) BasisJ260N11D20B448.proved) BasisJ260N11D20B480.proved) BasisJ260N11D20B512.proved) BasisJ260N11D20B544.proved) BasisJ260N11D20B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry403

namespace Joint104.Literal.AngularCompletion.Entry403
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(1165325538180460, 369410281191220)]
def process := scan 0 233 51 points grid260.pick
def shifts := List.range 1
theorem both : degree 0 points = 233 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 233 := both.1
theorem last : terminal angle 233 51 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry403

namespace Joint104.Literal.AngularCompletion.Entry403
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid260.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots260,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid260.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry403
namespace Joint104.Literal.AngularCompletion.Entry403
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 19 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry403

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run400 : Run Joint104.Angular.Entries03 Angular.bounds03 16 4 :=
  (chain (chain (one Entry400.correct) (one Entry401.correct)) (chain (one Entry402.correct) (one Entry403.correct)))
#print axioms run400
end Joint104.Literal.AngularCompletion
