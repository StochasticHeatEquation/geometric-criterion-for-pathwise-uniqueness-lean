import Unified.Joint104.Knots295
import Unified.Joint104.Ranges05
import Unified.Joint104.ScanBasisJ295P5D2At0
import Unified.Joint104.ScanBasisJ295P9D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry704
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[64]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[64]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry704
namespace Joint104.Literal.AngularCompletion.Entry704
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295P5D2B0.xs ++ BasisJ295P5D2B32.xs ++ BasisJ295P5D2B64.xs ++ BasisJ295P5D2B96.xs ++ BasisJ295P5D2B128.xs ++ BasisJ295P5D2B160.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295P5D2B0.proved BasisJ295P5D2B32.proved) BasisJ295P5D2B64.proved) BasisJ295P5D2B96.proved) BasisJ295P5D2B128.proved) BasisJ295P5D2B160.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry704

namespace Joint104.Literal.AngularCompletion.Entry704
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(109997121277288496, 2667521364940197)]
def process := scan 0 223 57 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 223 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 223 := both.1
theorem last : terminal angle 223 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry704

namespace Joint104.Literal.AngularCompletion.Entry704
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
end Joint104.Literal.AngularCompletion.Entry704
namespace Joint104.Literal.AngularCompletion.Entry704
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 64 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry704

namespace Joint104.Literal.AngularCompletion.Entry705
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[65]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[65]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry705
namespace Joint104.Literal.AngularCompletion.Entry705
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295P5D2B0.xs ++ BasisJ295P5D2B32.xs ++ BasisJ295P5D2B64.xs ++ BasisJ295P5D2B96.xs ++ BasisJ295P5D2B128.xs ++ BasisJ295P5D2B160.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295P5D2B0.proved BasisJ295P5D2B32.proved) BasisJ295P5D2B64.proved) BasisJ295P5D2B96.proved) BasisJ295P5D2B128.proved) BasisJ295P5D2B160.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry705

namespace Joint104.Literal.AngularCompletion.Entry705
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(87815990311756533, 811654491299628)]
def process := scan 0 222 57 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 222 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 222 := both.1
theorem last : terminal angle 222 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry705

namespace Joint104.Literal.AngularCompletion.Entry705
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
end Joint104.Literal.AngularCompletion.Entry705
namespace Joint104.Literal.AngularCompletion.Entry705
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 65 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry705

namespace Joint104.Literal.AngularCompletion.Entry706
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[66]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[66]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry706
namespace Joint104.Literal.AngularCompletion.Entry706
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295P9D1B0.xs ++ BasisJ295P9D1B32.xs ++ BasisJ295P9D1B64.xs ++ BasisJ295P9D1B96.xs ++ BasisJ295P9D1B128.xs ++ BasisJ295P9D1B160.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295P9D1B0.proved BasisJ295P9D1B32.proved) BasisJ295P9D1B64.proved) BasisJ295P9D1B96.proved) BasisJ295P9D1B128.proved) BasisJ295P9D1B160.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry706

namespace Joint104.Literal.AngularCompletion.Entry706
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(39403100500842149, 526632446521844)]
def process := scan 0 222 56 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 222 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 222 := both.1
theorem last : terminal angle 222 56 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry706

namespace Joint104.Literal.AngularCompletion.Entry706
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
end Joint104.Literal.AngularCompletion.Entry706
namespace Joint104.Literal.AngularCompletion.Entry706
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 66 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry706

namespace Joint104.Literal.AngularCompletion.Entry707
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries05[67]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds05[67]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry707
namespace Joint104.Literal.AngularCompletion.Entry707
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ295P5D2B0.xs ++ BasisJ295P5D2B32.xs ++ BasisJ295P5D2B64.xs ++ BasisJ295P5D2B96.xs ++ BasisJ295P5D2B128.xs ++ BasisJ295P5D2B160.xs ++ BasisJ295P5D2B192.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ295P5D2B0.proved BasisJ295P5D2B32.proved) BasisJ295P5D2B64.proved) BasisJ295P5D2B96.proved) BasisJ295P5D2B128.proved) BasisJ295P5D2B160.proved) BasisJ295P5D2B192.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry707

namespace Joint104.Literal.AngularCompletion.Entry707
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(93117101456488180, 1049593881194198)]
def process := scan 0 224 57 points grid295.pick
def shifts := List.range 1
theorem both : degree 0 points = 224 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 224 := both.1
theorem last : terminal angle 224 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry707

namespace Joint104.Literal.AngularCompletion.Entry707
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
end Joint104.Literal.AngularCompletion.Entry707
namespace Joint104.Literal.AngularCompletion.Entry707
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries05 bounds05 67 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry707

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run704 : Run Joint104.Angular.Entries05 Angular.bounds05 64 4 :=
  (chain (chain (one Entry704.correct) (one Entry705.correct)) (chain (one Entry706.correct) (one Entry707.correct)))
#print axioms run704
end Joint104.Literal.AngularCompletion
