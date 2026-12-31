import Unified.Joint104.Knots295
import Unified.Joint104.Ranges05
import Unified.Joint104.ScanBasisJ295N11D20At0
import Unified.Joint104.ScanBasisJ295N11D20At1
import Unified.Joint104.ScanBasisJ295P9D1At0
import Unified.Joint104.ScanBasisJ295P9D1At1
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry680
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[40]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[40]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry680
namespace Joint104.Literal.AngularCompletion.Entry680
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295N11D20B0.xs ++ BasisJ295N11D20B32.xs ++ BasisJ295N11D20B64.xs ++ BasisJ295N11D20B96.xs ++ BasisJ295N11D20B128.xs ++ BasisJ295N11D20B160.xs ++ BasisJ295N11D20B192.xs ++ BasisJ295N11D20B224.xs ++ BasisJ295N11D20B256.xs ++ BasisJ295N11D20B288.xs ++ BasisJ295N11D20B320.xs ++ BasisJ295N11D20B352.xs ++ BasisJ295N11D20B384.xs ++ BasisJ295N11D20B416.xs ++ BasisJ295N11D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295N11D20B0.proved BasisJ295N11D20B32.proved) BasisJ295N11D20B64.proved) BasisJ295N11D20B96.proved) BasisJ295N11D20B128.proved) BasisJ295N11D20B160.proved) BasisJ295N11D20B192.proved) BasisJ295N11D20B224.proved) BasisJ295N11D20B256.proved) BasisJ295N11D20B288.proved) BasisJ295N11D20B320.proved) BasisJ295N11D20B352.proved) BasisJ295N11D20B384.proved) BasisJ295N11D20B416.proved) BasisJ295N11D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry680

namespace Joint104.Literal.AngularCompletion.Entry680
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(119712943482137279, 3671646785568126)]
def process := scan 0 226 57 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry680

namespace Joint104.Literal.AngularCompletion.Entry680
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid295.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots295,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid295.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry680
namespace Joint104.Literal.AngularCompletion.Entry680
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 40 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry680

namespace Joint104.Literal.AngularCompletion.Entry681
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[41]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[41]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry681
namespace Joint104.Literal.AngularCompletion.Entry681
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295N11D20B0.xs ++ BasisJ295N11D20B32.xs ++ BasisJ295N11D20B64.xs ++ BasisJ295N11D20B96.xs ++ BasisJ295N11D20B128.xs ++ BasisJ295N11D20B160.xs ++ BasisJ295N11D20B192.xs ++ BasisJ295N11D20B224.xs ++ BasisJ295N11D20B256.xs ++ BasisJ295N11D20B288.xs ++ BasisJ295N11D20B320.xs ++ BasisJ295N11D20B352.xs ++ BasisJ295N11D20B384.xs ++ BasisJ295N11D20B416.xs ++ BasisJ295N11D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295N11D20B0.proved BasisJ295N11D20B32.proved) BasisJ295N11D20B64.proved) BasisJ295N11D20B96.proved) BasisJ295N11D20B128.proved) BasisJ295N11D20B160.proved) BasisJ295N11D20B192.proved) BasisJ295N11D20B224.proved) BasisJ295N11D20B256.proved) BasisJ295N11D20B288.proved) BasisJ295N11D20B320.proved) BasisJ295N11D20B352.proved) BasisJ295N11D20B384.proved) BasisJ295N11D20B416.proved) BasisJ295N11D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry681

namespace Joint104.Literal.AngularCompletion.Entry681
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(116868839268188541, 2784505240515986)]
def process := scan 0 226 57 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry681

namespace Joint104.Literal.AngularCompletion.Entry681
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid295.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots295,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid295.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry681
namespace Joint104.Literal.AngularCompletion.Entry681
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 41 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry681

namespace Joint104.Literal.AngularCompletion.Entry682
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[42]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[42]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry682
namespace Joint104.Literal.AngularCompletion.Entry682
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295N11D20B0.xs ++ BasisJ295N11D20B32.xs ++ BasisJ295N11D20B64.xs ++ BasisJ295N11D20B96.xs ++ BasisJ295N11D20B128.xs ++ BasisJ295N11D20B160.xs ++ BasisJ295N11D20B192.xs ++ BasisJ295N11D20B224.xs ++ BasisJ295N11D20B256.xs ++ BasisJ295N11D20B288.xs ++ BasisJ295N11D20B320.xs ++ BasisJ295N11D20B352.xs ++ BasisJ295N11D20B384.xs ++ BasisJ295N11D20B416.xs ++ BasisJ295N11D20B448.xs ++ BasisJ295N11D20B480.xs ++ BasisJ295N11D20B512.xs ++ BasisJ295N11D20B544.xs ++ BasisJ295N11D20B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295N11D20B0.proved BasisJ295N11D20B32.proved) BasisJ295N11D20B64.proved) BasisJ295N11D20B96.proved) BasisJ295N11D20B128.proved) BasisJ295N11D20B160.proved) BasisJ295N11D20B192.proved) BasisJ295N11D20B224.proved) BasisJ295N11D20B256.proved) BasisJ295N11D20B288.proved) BasisJ295N11D20B320.proved) BasisJ295N11D20B352.proved) BasisJ295N11D20B384.proved) BasisJ295N11D20B416.proved) BasisJ295N11D20B448.proved) BasisJ295N11D20B480.proved) BasisJ295N11D20B512.proved) BasisJ295N11D20B544.proved) BasisJ295N11D20B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry682

namespace Joint104.Literal.AngularCompletion.Entry682
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(1923411103463641, 6693244864024810)]
def process := scan 0 232 51 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 232 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 232 := both.1
theorem last : terminal angle 232 51 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry682

namespace Joint104.Literal.AngularCompletion.Entry682
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid295.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots295,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid295.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry682
namespace Joint104.Literal.AngularCompletion.Entry682
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 42 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry682

namespace Joint104.Literal.AngularCompletion.Entry683
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[43]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[43]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry683
namespace Joint104.Literal.AngularCompletion.Entry683
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295P9D1B0.xs ++ BasisJ295P9D1B32.xs ++ BasisJ295P9D1B64.xs ++ BasisJ295P9D1B96.xs ++ BasisJ295P9D1B128.xs ++ BasisJ295P9D1B160.xs ++ BasisJ295P9D1B192.xs ++ BasisJ295P9D1B224.xs ++ BasisJ295P9D1B256.xs ++ BasisJ295P9D1B288.xs ++ BasisJ295P9D1B320.xs ++ BasisJ295P9D1B352.xs ++ BasisJ295P9D1B384.xs ++ BasisJ295P9D1B416.xs ++ BasisJ295P9D1B448.xs ++ BasisJ295P9D1B480.xs ++ BasisJ295P9D1B512.xs ++ BasisJ295P9D1B544.xs ++ BasisJ295P9D1B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295P9D1B0.proved BasisJ295P9D1B32.proved) BasisJ295P9D1B64.proved) BasisJ295P9D1B96.proved) BasisJ295P9D1B128.proved) BasisJ295P9D1B160.proved) BasisJ295P9D1B192.proved) BasisJ295P9D1B224.proved) BasisJ295P9D1B256.proved) BasisJ295P9D1B288.proved) BasisJ295P9D1B320.proved) BasisJ295P9D1B352.proved) BasisJ295P9D1B384.proved) BasisJ295P9D1B416.proved) BasisJ295P9D1B448.proved) BasisJ295P9D1B480.proved) BasisJ295P9D1B512.proved) BasisJ295P9D1B544.proved) BasisJ295P9D1B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry683

namespace Joint104.Literal.AngularCompletion.Entry683
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(1781000326144345, 2018486128588499)]
def process := scan 0 232 51 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 232 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 232 := both.1
theorem last : terminal angle 232 51 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry683

namespace Joint104.Literal.AngularCompletion.Entry683
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid295.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots295,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid295.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry683
namespace Joint104.Literal.AngularCompletion.Entry683
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 43 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry683

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run680 : Run Joint104.Angular.Entries05 Angular.bounds05 40 4 :=
  (chain (chain (one Entry680.correct) (one Entry681.correct)) (chain (one Entry682.correct) (one Entry683.correct)))
#print axioms run680
end Joint104.Literal.AngularCompletion
