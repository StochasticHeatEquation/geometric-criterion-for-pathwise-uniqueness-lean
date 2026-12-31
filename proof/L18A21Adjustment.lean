import L35Original
import L18A21Stamped

noncomputable section
namespace L18Link19
open Joint104
open CertTree CertOrdered CertAmp CertStream CertConversion CertLiteral CertPaper
open Unified.Theory06 SHEUnified.R1
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1024

open CertBoxes CertDot Unified.Local19
open Old104Geometry

theorem locked_adjust {i : Fin 35} (o : Origin i) :
    (localBox21 i).U.n = o.b.nx ∧ (localBox21 i).V.n = o.b.nb ∧
    adj (localBox21 i).U (localBox21 i).V (M (box i)) =
      (o.r.charge:ℤ)-o.r.deduction :=
  originAdjustment _ o.hr o.hm o.good

theorem locked_points {i : Fin 35} (o : Origin i) :
    (∀ j : Fin (localBox21 i).U.n, Old104Adapter.localXReal o.r
      (Old104Adapter.normalized j) = (localBox21 i).U.point j) ∧
    (∀ k : Fin (localBox21 i).V.n, Old104Adapter.localYReal o.r
      (Old104Adapter.normalized k) = (localBox21 i).V.point k) :=
  originNodes _ o.hm o.good o.src

theorem locked_zero {i : Fin 35} (o : Origin i) {es : List ℤ}
    (he : Bernstein.chargeAtZero o.row = some es) (j : ℕ) (hj : j < 15) :
    ⌈2^38 * allowance (box i) j⌉ ≤ es[j]?.getD 0 :=
  originExtra o.hm he j hj

#print CertApply.Upper
#check CertConversion.convert2
#check CertConversion.convert3
#check Old104Semantic.old_finish_upper

#print axioms locked_adjust
#print axioms locked_points
#print axioms locked_zero
end L18Link19
end
