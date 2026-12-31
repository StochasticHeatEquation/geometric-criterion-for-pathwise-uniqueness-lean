import Unified.Joint104.Knots372
import Unified.Joint104.Ranges13
import Unified.Joint104.ScanBasisJ372N11D20At0
import Unified.Joint104.ScanBasisJ372N11D20At1
import Unified.Joint104.ScanBasisJ372N19D20At0
import Unified.Joint104.ScanBasisJ372N19D20At1
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1688
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries13[24]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds13[24]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1688
namespace Joint104.Literal.AngularCompletion.Entry1688
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ372N19D20B0.xs ++ BasisJ372N19D20B32.xs ++ BasisJ372N19D20B64.xs ++ BasisJ372N19D20B96.xs ++ BasisJ372N19D20B128.xs ++ BasisJ372N19D20B160.xs ++ BasisJ372N19D20B192.xs ++ BasisJ372N19D20B224.xs ++ BasisJ372N19D20B256.xs ++ BasisJ372N19D20B288.xs ++ BasisJ372N19D20B320.xs ++ BasisJ372N19D20B352.xs ++ BasisJ372N19D20B384.xs ++ BasisJ372N19D20B416.xs ++ BasisJ372N19D20B448.xs ++ BasisJ372N19D20B480.xs ++ BasisJ372N19D20B512.xs ++ BasisJ372N19D20B544.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ372N19D20B0.proved BasisJ372N19D20B32.proved) BasisJ372N19D20B64.proved) BasisJ372N19D20B96.proved) BasisJ372N19D20B128.proved) BasisJ372N19D20B160.proved) BasisJ372N19D20B192.proved) BasisJ372N19D20B224.proved) BasisJ372N19D20B256.proved) BasisJ372N19D20B288.proved) BasisJ372N19D20B320.proved) BasisJ372N19D20B352.proved) BasisJ372N19D20B384.proved) BasisJ372N19D20B416.proved) BasisJ372N19D20B448.proved) BasisJ372N19D20B480.proved) BasisJ372N19D20B512.proved) BasisJ372N19D20B544.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1688

namespace Joint104.Literal.AngularCompletion.Entry1688
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(79966342624277073, 389751912908460)]
def process := scan 0 228 57 points grid372.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1688

namespace Joint104.Literal.AngularCompletion.Entry1688
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid372.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots372,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid372.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1688
namespace Joint104.Literal.AngularCompletion.Entry1688
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries13 bounds13 24 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1688

namespace Joint104.Literal.AngularCompletion.Entry1689
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries13[25]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds13[25]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1689
namespace Joint104.Literal.AngularCompletion.Entry1689
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ372N19D20B0.xs ++ BasisJ372N19D20B32.xs ++ BasisJ372N19D20B64.xs ++ BasisJ372N19D20B96.xs ++ BasisJ372N19D20B128.xs ++ BasisJ372N19D20B160.xs ++ BasisJ372N19D20B192.xs ++ BasisJ372N19D20B224.xs ++ BasisJ372N19D20B256.xs ++ BasisJ372N19D20B288.xs ++ BasisJ372N19D20B320.xs ++ BasisJ372N19D20B352.xs ++ BasisJ372N19D20B384.xs ++ BasisJ372N19D20B416.xs ++ BasisJ372N19D20B448.xs ++ BasisJ372N19D20B480.xs ++ BasisJ372N19D20B512.xs ++ BasisJ372N19D20B544.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ372N19D20B0.proved BasisJ372N19D20B32.proved) BasisJ372N19D20B64.proved) BasisJ372N19D20B96.proved) BasisJ372N19D20B128.proved) BasisJ372N19D20B160.proved) BasisJ372N19D20B192.proved) BasisJ372N19D20B224.proved) BasisJ372N19D20B256.proved) BasisJ372N19D20B288.proved) BasisJ372N19D20B320.proved) BasisJ372N19D20B352.proved) BasisJ372N19D20B384.proved) BasisJ372N19D20B416.proved) BasisJ372N19D20B448.proved) BasisJ372N19D20B480.proved) BasisJ372N19D20B512.proved) BasisJ372N19D20B544.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1689

namespace Joint104.Literal.AngularCompletion.Entry1689
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(101976371964783072, 2208070203956110)]
def process := scan 0 227 57 points grid372.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1689

namespace Joint104.Literal.AngularCompletion.Entry1689
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid372.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots372,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid372.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1689
namespace Joint104.Literal.AngularCompletion.Entry1689
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries13 bounds13 25 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1689

namespace Joint104.Literal.AngularCompletion.Entry1690
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries13[26]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds13[26]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1690
namespace Joint104.Literal.AngularCompletion.Entry1690
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ372N19D20B0.xs ++ BasisJ372N19D20B32.xs ++ BasisJ372N19D20B64.xs ++ BasisJ372N19D20B96.xs ++ BasisJ372N19D20B128.xs ++ BasisJ372N19D20B160.xs ++ BasisJ372N19D20B192.xs ++ BasisJ372N19D20B224.xs ++ BasisJ372N19D20B256.xs ++ BasisJ372N19D20B288.xs ++ BasisJ372N19D20B320.xs ++ BasisJ372N19D20B352.xs ++ BasisJ372N19D20B384.xs ++ BasisJ372N19D20B416.xs ++ BasisJ372N19D20B448.xs ++ BasisJ372N19D20B480.xs ++ BasisJ372N19D20B512.xs ++ BasisJ372N19D20B544.xs ++ BasisJ372N19D20B576.xs ++ BasisJ372N19D20B608.xs ++ BasisJ372N19D20B640.xs ++ BasisJ372N19D20B672.xs ++ BasisJ372N19D20B704.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ372N19D20B0.proved BasisJ372N19D20B32.proved) BasisJ372N19D20B64.proved) BasisJ372N19D20B96.proved) BasisJ372N19D20B128.proved) BasisJ372N19D20B160.proved) BasisJ372N19D20B192.proved) BasisJ372N19D20B224.proved) BasisJ372N19D20B256.proved) BasisJ372N19D20B288.proved) BasisJ372N19D20B320.proved) BasisJ372N19D20B352.proved) BasisJ372N19D20B384.proved) BasisJ372N19D20B416.proved) BasisJ372N19D20B448.proved) BasisJ372N19D20B480.proved) BasisJ372N19D20B512.proved) BasisJ372N19D20B544.proved) BasisJ372N19D20B576.proved) BasisJ372N19D20B608.proved) BasisJ372N19D20B640.proved) BasisJ372N19D20B672.proved) BasisJ372N19D20B704.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1690

namespace Joint104.Literal.AngularCompletion.Entry1690
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(2124111929591992, 1692831294617625)]
def process := scan 0 234 51 points grid372.pick
def shifts := List.range 1
theorem both : degree 0 points = 234 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 234 := both.1
theorem last : terminal angle 234 51 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1690

namespace Joint104.Literal.AngularCompletion.Entry1690
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid372.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots372,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid372.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1690
namespace Joint104.Literal.AngularCompletion.Entry1690
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries13 bounds13 26 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1690

namespace Joint104.Literal.AngularCompletion.Entry1691
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries13[27]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds13[27]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1691
namespace Joint104.Literal.AngularCompletion.Entry1691
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ372N11D20B0.xs ++ BasisJ372N11D20B32.xs ++ BasisJ372N11D20B64.xs ++ BasisJ372N11D20B96.xs ++ BasisJ372N11D20B128.xs ++ BasisJ372N11D20B160.xs ++ BasisJ372N11D20B192.xs ++ BasisJ372N11D20B224.xs ++ BasisJ372N11D20B256.xs ++ BasisJ372N11D20B288.xs ++ BasisJ372N11D20B320.xs ++ BasisJ372N11D20B352.xs ++ BasisJ372N11D20B384.xs ++ BasisJ372N11D20B416.xs ++ BasisJ372N11D20B448.xs ++ BasisJ372N11D20B480.xs ++ BasisJ372N11D20B512.xs ++ BasisJ372N11D20B544.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ372N11D20B0.proved BasisJ372N11D20B32.proved) BasisJ372N11D20B64.proved) BasisJ372N11D20B96.proved) BasisJ372N11D20B128.proved) BasisJ372N11D20B160.proved) BasisJ372N11D20B192.proved) BasisJ372N11D20B224.proved) BasisJ372N11D20B256.proved) BasisJ372N11D20B288.proved) BasisJ372N11D20B320.proved) BasisJ372N11D20B352.proved) BasisJ372N11D20B384.proved) BasisJ372N11D20B416.proved) BasisJ372N11D20B448.proved) BasisJ372N11D20B480.proved) BasisJ372N11D20B512.proved) BasisJ372N11D20B544.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1691

namespace Joint104.Literal.AngularCompletion.Entry1691
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(102201221526808383, 2179899984560538)]
def process := scan 0 227 57 points grid372.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1691

namespace Joint104.Literal.AngularCompletion.Entry1691
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid372.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots372,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid372.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1691
namespace Joint104.Literal.AngularCompletion.Entry1691
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries13 bounds13 27 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1691

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1688 : Run Joint104.Angular.Entries13 Angular.bounds13 24 4 :=
  (chain (chain (one Entry1688.correct) (one Entry1689.correct)) (chain (one Entry1690.correct) (one Entry1691.correct)))
#print axioms run1688
end Joint104.Literal.AngularCompletion
