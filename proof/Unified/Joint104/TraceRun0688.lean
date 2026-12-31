import Unified.Joint104.Knots295
import Unified.Joint104.Ranges05
import Unified.Joint104.ScanBasisJ295N11D20At0
import Unified.Joint104.ScanBasisJ295N19D20At0
import Unified.Joint104.ScanBasisJ295P9D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry688
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[48]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[48]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry688
namespace Joint104.Literal.AngularCompletion.Entry688
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295N11D20B0.xs ++ BasisJ295N11D20B32.xs ++ BasisJ295N11D20B64.xs ++ BasisJ295N11D20B96.xs ++ BasisJ295N11D20B128.xs ++ BasisJ295N11D20B160.xs ++ BasisJ295N11D20B192.xs ++ BasisJ295N11D20B224.xs ++ BasisJ295N11D20B256.xs ++ BasisJ295N11D20B288.xs ++ BasisJ295N11D20B320.xs ++ BasisJ295N11D20B352.xs ++ BasisJ295N11D20B384.xs ++ BasisJ295N11D20B416.xs ++ BasisJ295N11D20B448.xs ++ BasisJ295N11D20B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295N11D20B0.proved BasisJ295N11D20B32.proved) BasisJ295N11D20B64.proved) BasisJ295N11D20B96.proved) BasisJ295N11D20B128.proved) BasisJ295N11D20B160.proved) BasisJ295N11D20B192.proved) BasisJ295N11D20B224.proved) BasisJ295N11D20B256.proved) BasisJ295N11D20B288.proved) BasisJ295N11D20B320.proved) BasisJ295N11D20B352.proved) BasisJ295N11D20B384.proved) BasisJ295N11D20B416.proved) BasisJ295N11D20B448.proved) BasisJ295N11D20B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry688

namespace Joint104.Literal.AngularCompletion.Entry688
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(7092043661057238, 2817511914354706)]
def process := scan 0 230 53 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 230 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 230 := both.1
theorem last : terminal angle 230 53 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry688

namespace Joint104.Literal.AngularCompletion.Entry688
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
end Joint104.Literal.AngularCompletion.Entry688
namespace Joint104.Literal.AngularCompletion.Entry688
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 48 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry688

namespace Joint104.Literal.AngularCompletion.Entry689
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[49]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[49]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry689
namespace Joint104.Literal.AngularCompletion.Entry689
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295P9D1B0.xs ++ BasisJ295P9D1B32.xs ++ BasisJ295P9D1B64.xs ++ BasisJ295P9D1B96.xs ++ BasisJ295P9D1B128.xs ++ BasisJ295P9D1B160.xs ++ BasisJ295P9D1B192.xs ++ BasisJ295P9D1B224.xs ++ BasisJ295P9D1B256.xs ++ BasisJ295P9D1B288.xs ++ BasisJ295P9D1B320.xs ++ BasisJ295P9D1B352.xs ++ BasisJ295P9D1B384.xs ++ BasisJ295P9D1B416.xs ++ BasisJ295P9D1B448.xs ++ BasisJ295P9D1B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295P9D1B0.proved BasisJ295P9D1B32.proved) BasisJ295P9D1B64.proved) BasisJ295P9D1B96.proved) BasisJ295P9D1B128.proved) BasisJ295P9D1B160.proved) BasisJ295P9D1B192.proved) BasisJ295P9D1B224.proved) BasisJ295P9D1B256.proved) BasisJ295P9D1B288.proved) BasisJ295P9D1B320.proved) BasisJ295P9D1B352.proved) BasisJ295P9D1B384.proved) BasisJ295P9D1B416.proved) BasisJ295P9D1B448.proved) BasisJ295P9D1B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry689

namespace Joint104.Literal.AngularCompletion.Entry689
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(3006199698442450, 947457813763753)]
def process := scan 0 230 52 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 230 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 230 := both.1
theorem last : terminal angle 230 52 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry689

namespace Joint104.Literal.AngularCompletion.Entry689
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
end Joint104.Literal.AngularCompletion.Entry689
namespace Joint104.Literal.AngularCompletion.Entry689
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 49 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry689

namespace Joint104.Literal.AngularCompletion.Entry690
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[50]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[50]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry690
namespace Joint104.Literal.AngularCompletion.Entry690
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295N19D20B0.xs ++ BasisJ295N19D20B32.xs ++ BasisJ295N19D20B64.xs ++ BasisJ295N19D20B96.xs ++ BasisJ295N19D20B128.xs ++ BasisJ295N19D20B160.xs ++ BasisJ295N19D20B192.xs ++ BasisJ295N19D20B224.xs ++ BasisJ295N19D20B256.xs ++ BasisJ295N19D20B288.xs ++ BasisJ295N19D20B320.xs ++ BasisJ295N19D20B352.xs ++ BasisJ295N19D20B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295N19D20B0.proved BasisJ295N19D20B32.proved) BasisJ295N19D20B64.proved) BasisJ295N19D20B96.proved) BasisJ295N19D20B128.proved) BasisJ295N19D20B160.proved) BasisJ295N19D20B192.proved) BasisJ295N19D20B224.proved) BasisJ295N19D20B256.proved) BasisJ295N19D20B288.proved) BasisJ295N19D20B320.proved) BasisJ295N19D20B352.proved) BasisJ295N19D20B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry690

namespace Joint104.Literal.AngularCompletion.Entry690
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(77395201752794528, 104539819487978)]
def process := scan 0 229 57 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry690

namespace Joint104.Literal.AngularCompletion.Entry690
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
end Joint104.Literal.AngularCompletion.Entry690
namespace Joint104.Literal.AngularCompletion.Entry690
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 50 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry690

namespace Joint104.Literal.AngularCompletion.Entry691
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[51]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[51]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry691
namespace Joint104.Literal.AngularCompletion.Entry691
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295N11D20B0.xs ++ BasisJ295N11D20B32.xs ++ BasisJ295N11D20B64.xs ++ BasisJ295N11D20B96.xs ++ BasisJ295N11D20B128.xs ++ BasisJ295N11D20B160.xs ++ BasisJ295N11D20B192.xs ++ BasisJ295N11D20B224.xs ++ BasisJ295N11D20B256.xs ++ BasisJ295N11D20B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295N11D20B0.proved BasisJ295N11D20B32.proved) BasisJ295N11D20B64.proved) BasisJ295N11D20B96.proved) BasisJ295N11D20B128.proved) BasisJ295N11D20B160.proved) BasisJ295N11D20B192.proved) BasisJ295N11D20B224.proved) BasisJ295N11D20B256.proved) BasisJ295N11D20B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry691

namespace Joint104.Literal.AngularCompletion.Entry691
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(133497072842901003, 6232691190933235)]
def process := scan 0 225 57 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry691

namespace Joint104.Literal.AngularCompletion.Entry691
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
end Joint104.Literal.AngularCompletion.Entry691
namespace Joint104.Literal.AngularCompletion.Entry691
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 51 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry691

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run688 : Run Joint104.Angular.Entries05 Angular.bounds05 48 4 :=
  (chain (chain (one Entry688.correct) (one Entry689.correct)) (chain (one Entry690.correct) (one Entry691.correct)))
#print axioms run688
end Joint104.Literal.AngularCompletion
