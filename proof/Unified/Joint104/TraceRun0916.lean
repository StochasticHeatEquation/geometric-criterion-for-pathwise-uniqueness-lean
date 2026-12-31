import Unified.Joint104.Knots315
import Unified.Joint104.Ranges07
import Unified.Joint104.ScanBasisJ315N11D20At0
import Unified.Joint104.ScanBasisJ315N19D20At0
import Unified.Joint104.ScanBasisJ315P13D20At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry916
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries07[20]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds07[20]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry916
namespace Joint104.Literal.AngularCompletion.Entry916
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315N19D20B0.xs ++ BasisJ315N19D20B32.xs ++ BasisJ315N19D20B64.xs ++ BasisJ315N19D20B96.xs ++ BasisJ315N19D20B128.xs ++ BasisJ315N19D20B160.xs ++ BasisJ315N19D20B192.xs ++ BasisJ315N19D20B224.xs ++ BasisJ315N19D20B256.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315N19D20B0.proved BasisJ315N19D20B32.proved) BasisJ315N19D20B64.proved) BasisJ315N19D20B96.proved) BasisJ315N19D20B128.proved) BasisJ315N19D20B160.proved) BasisJ315N19D20B192.proved) BasisJ315N19D20B224.proved) BasisJ315N19D20B256.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry916

namespace Joint104.Literal.AngularCompletion.Entry916
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(74719529583335465, 105916894186270)]
def process := scan 0 229 57 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry916

namespace Joint104.Literal.AngularCompletion.Entry916
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid315.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots315,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid315.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry916
namespace Joint104.Literal.AngularCompletion.Entry916
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries07 bounds07 20 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry916

namespace Joint104.Literal.AngularCompletion.Entry917
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries07[21]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds07[21]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry917
namespace Joint104.Literal.AngularCompletion.Entry917
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315N11D20B0.xs ++ BasisJ315N11D20B32.xs ++ BasisJ315N11D20B64.xs ++ BasisJ315N11D20B96.xs ++ BasisJ315N11D20B128.xs ++ BasisJ315N11D20B160.xs ++ BasisJ315N11D20B192.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315N11D20B0.proved BasisJ315N11D20B32.proved) BasisJ315N11D20B64.proved) BasisJ315N11D20B96.proved) BasisJ315N11D20B128.proved) BasisJ315N11D20B160.proved) BasisJ315N11D20B192.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry917

namespace Joint104.Literal.AngularCompletion.Entry917
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(105800706946225400, 1792166750494476)]
def process := scan 0 224 57 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 224 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 224 := both.1
theorem last : terminal angle 224 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry917

namespace Joint104.Literal.AngularCompletion.Entry917
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid315.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots315,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid315.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry917
namespace Joint104.Literal.AngularCompletion.Entry917
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries07 bounds07 21 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry917

namespace Joint104.Literal.AngularCompletion.Entry918
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries07[22]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds07[22]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry918
namespace Joint104.Literal.AngularCompletion.Entry918
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315N19D20B0.xs ++ BasisJ315N19D20B32.xs ++ BasisJ315N19D20B64.xs ++ BasisJ315N19D20B96.xs ++ BasisJ315N19D20B128.xs ++ BasisJ315N19D20B160.xs ++ BasisJ315N19D20B192.xs ++ BasisJ315N19D20B224.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315N19D20B0.proved BasisJ315N19D20B32.proved) BasisJ315N19D20B64.proved) BasisJ315N19D20B96.proved) BasisJ315N19D20B128.proved) BasisJ315N19D20B160.proved) BasisJ315N19D20B192.proved) BasisJ315N19D20B224.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry918

namespace Joint104.Literal.AngularCompletion.Entry918
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(74719632577907962, 104649398721547)]
def process := scan 0 229 57 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry918

namespace Joint104.Literal.AngularCompletion.Entry918
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid315.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots315,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid315.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry918
namespace Joint104.Literal.AngularCompletion.Entry918
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries07 bounds07 22 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry918

namespace Joint104.Literal.AngularCompletion.Entry919
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries07[23]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds07[23]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry919
namespace Joint104.Literal.AngularCompletion.Entry919
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315P13D20B0.xs ++ BasisJ315P13D20B32.xs ++ BasisJ315P13D20B64.xs ++ BasisJ315P13D20B96.xs ++ BasisJ315P13D20B128.xs ++ BasisJ315P13D20B160.xs ++ BasisJ315P13D20B192.xs ++ BasisJ315P13D20B224.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315P13D20B0.proved BasisJ315P13D20B32.proved) BasisJ315P13D20B64.proved) BasisJ315P13D20B96.proved) BasisJ315P13D20B128.proved) BasisJ315P13D20B160.proved) BasisJ315P13D20B192.proved) BasisJ315P13D20B224.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry919

namespace Joint104.Literal.AngularCompletion.Entry919
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(83703233912429986, 830548084382154)]
def process := scan 0 225 57 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry919

namespace Joint104.Literal.AngularCompletion.Entry919
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid315.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots315,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid315.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry919
namespace Joint104.Literal.AngularCompletion.Entry919
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries07 bounds07 23 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry919

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run916 : Run Joint104.Angular.Entries07 Angular.bounds07 20 4 :=
  (chain (chain (one Entry916.correct) (one Entry917.correct)) (chain (one Entry918.correct) (one Entry919.correct)))
#print axioms run916
end Joint104.Literal.AngularCompletion
