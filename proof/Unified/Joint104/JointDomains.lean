import Unified.Joint104.DomainGuards
import Unified.Joint104.ShiftTerms
import Unified.Joint104.ExpDomain
import Unified.Joint104.IndexBound

namespace Joint104.Literal
open Fixed Upstream AngularCompletion

structure JointDomains : Prop extends Guards where
  normalize : Legal one r1 ∧ Legal x1 r2 ∧ Legal x2 r3 ∧ Legal x3 r4 ∧
    0 ≤ x4.lo ∧ x4.hi ≤ S/8 ∧
    Root (mul (point 2) piGrid) r5 ∧ 0 < r5.lo ∧ normal.hi = (phi : Int)
  spans : (Width.span 0).a * 2^30 = (Width.span 0).d ∧ ∀ p < 55, Width.validSpan p = true
  inverse : ∀ n : Int, n < 0 →
    0 < (positiveExp (-n)).lo ∧ (positiveExp (-n)).lo ≤ (positiveExp (-n)).hi ∧
      fastExp n = divide one (positiveExp (-n))
  knots : ∀ vs : List (List Nat), ∀ row ∈ vs, ∀ v ∈ row,
    SafeIndex (bits (greatest (vs.map greatest))) v

theorem jointDomains : JointDomains :=
  ⟨guards,Fixed.normalization,Width.panelSequence,negativeExpDomain,indexBound⟩

#print axioms jointDomains
end Joint104.Literal
