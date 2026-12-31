import Unified.Joint104.Knots315
import Unified.Joint104.Ranges07
import Unified.Joint104.ScanBasisJ315P5D2At0
import Unified.Joint104.ScanBasisJ315P9D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry920
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries07[24]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds07[24]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry920
namespace Joint104.Literal.AngularCompletion.Entry920
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315P5D2B0.xs ++ BasisJ315P5D2B32.xs ++ BasisJ315P5D2B64.xs ++ BasisJ315P5D2B96.xs ++ BasisJ315P5D2B128.xs ++ BasisJ315P5D2B160.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315P5D2B0.proved BasisJ315P5D2B32.proved) BasisJ315P5D2B64.proved) BasisJ315P5D2B96.proved) BasisJ315P5D2B128.proved) BasisJ315P5D2B160.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry920

namespace Joint104.Literal.AngularCompletion.Entry920
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(111386160535610198, 2961998669650064)]
def process := scan 0 223 57 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 223 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 223 := both.1
theorem last : terminal angle 223 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry920

namespace Joint104.Literal.AngularCompletion.Entry920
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
end Joint104.Literal.AngularCompletion.Entry920
namespace Joint104.Literal.AngularCompletion.Entry920
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries07 bounds07 24 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry920

namespace Joint104.Literal.AngularCompletion.Entry921
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries07[25]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds07[25]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry921
namespace Joint104.Literal.AngularCompletion.Entry921
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315P5D2B0.xs ++ BasisJ315P5D2B32.xs ++ BasisJ315P5D2B64.xs ++ BasisJ315P5D2B96.xs ++ BasisJ315P5D2B128.xs ++ BasisJ315P5D2B160.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315P5D2B0.proved BasisJ315P5D2B32.proved) BasisJ315P5D2B64.proved) BasisJ315P5D2B96.proved) BasisJ315P5D2B128.proved) BasisJ315P5D2B160.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry921

namespace Joint104.Literal.AngularCompletion.Entry921
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(89025578222544175, 953516941727930)]
def process := scan 0 222 57 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 222 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 222 := both.1
theorem last : terminal angle 222 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry921

namespace Joint104.Literal.AngularCompletion.Entry921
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
end Joint104.Literal.AngularCompletion.Entry921
namespace Joint104.Literal.AngularCompletion.Entry921
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries07 bounds07 25 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry921

namespace Joint104.Literal.AngularCompletion.Entry922
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries07[26]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds07[26]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry922
namespace Joint104.Literal.AngularCompletion.Entry922
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315P9D1B0.xs ++ BasisJ315P9D1B32.xs ++ BasisJ315P9D1B64.xs ++ BasisJ315P9D1B96.xs ++ BasisJ315P9D1B128.xs ++ BasisJ315P9D1B160.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315P9D1B0.proved BasisJ315P9D1B32.proved) BasisJ315P9D1B64.proved) BasisJ315P9D1B96.proved) BasisJ315P9D1B128.proved) BasisJ315P9D1B160.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry922

namespace Joint104.Literal.AngularCompletion.Entry922
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(40369505097293497, 664459171364291)]
def process := scan 0 222 56 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 222 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 222 := both.1
theorem last : terminal angle 222 56 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry922

namespace Joint104.Literal.AngularCompletion.Entry922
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
end Joint104.Literal.AngularCompletion.Entry922
namespace Joint104.Literal.AngularCompletion.Entry922
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries07 bounds07 26 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry922

namespace Joint104.Literal.AngularCompletion.Entry923
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries07[27]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds07[27]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry923
namespace Joint104.Literal.AngularCompletion.Entry923
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315P5D2B0.xs ++ BasisJ315P5D2B32.xs ++ BasisJ315P5D2B64.xs ++ BasisJ315P5D2B96.xs ++ BasisJ315P5D2B128.xs ++ BasisJ315P5D2B160.xs ++ BasisJ315P5D2B192.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315P5D2B0.proved BasisJ315P5D2B32.proved) BasisJ315P5D2B64.proved) BasisJ315P5D2B96.proved) BasisJ315P5D2B128.proved) BasisJ315P5D2B160.proved) BasisJ315P5D2B192.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry923

namespace Joint104.Literal.AngularCompletion.Entry923
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(94497291469161764, 1219937238428359)]
def process := scan 0 224 57 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 224 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 224 := both.1
theorem last : terminal angle 224 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry923

namespace Joint104.Literal.AngularCompletion.Entry923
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
end Joint104.Literal.AngularCompletion.Entry923
namespace Joint104.Literal.AngularCompletion.Entry923
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries07 bounds07 27 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry923

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run920 : Run Joint104.Angular.Entries07 Angular.bounds07 24 4 :=
  (chain (chain (one Entry920.correct) (one Entry921.correct)) (chain (one Entry922.correct) (one Entry923.correct)))
#print axioms run920
end Joint104.Literal.AngularCompletion
