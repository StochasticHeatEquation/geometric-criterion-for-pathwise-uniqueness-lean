import Unified.Joint104.DeriveInitial
import Unified.Joint104.DerivePage00
import Unified.Joint104.DerivePage01
import Unified.Joint104.DerivePage02
import Unified.Joint104.DerivePage03
import Unified.Joint104.DerivePage04
import Unified.Joint104.DerivePage05
import Unified.Joint104.DerivePage06
import Unified.Joint104.DerivePage07
import Unified.Joint104.DerivePage08
import Unified.Joint104.DerivePage09
import Unified.Joint104.DerivePage10
import Unified.Joint104.DerivePage11
import Unified.Joint104.DerivePage12
import Unified.Joint104.DerivePage13
import Unified.Joint104.DerivePage14
import Unified.Joint104.DerivePage15
import Unified.Joint104.DerivePage16
import Unified.Joint104.DerivePage17
import Unified.Joint104.DerivePage18
import Unified.Joint104.DerivePage19
import Unified.Joint104.DerivePage20
import Unified.Joint104.DerivePage21
import Unified.Joint104.DerivePage22
import Unified.Joint104.AllScale

namespace Joint104.Base
open Theory01 Theory01.Framing Theory01.Usage

theorem agreeingAll : scan agreeing specs lines = true :=
  mergeScan agreeingInitial (mergeScan (mergeScan (mergeScan (mergeScan agreeingPage00 agreeingPage01) (mergeScan agreeingPage02 (mergeScan agreeingPage03 agreeingPage04))) (mergeScan (mergeScan agreeingPage05 (mergeScan agreeingPage06 agreeingPage07)) (mergeScan agreeingPage08 (mergeScan agreeingPage09 agreeingPage10)))) (mergeScan (mergeScan (mergeScan agreeingPage11 (mergeScan agreeingPage12 agreeingPage13)) (mergeScan agreeingPage14 (mergeScan agreeingPage15 agreeingPage16))) (mergeScan (mergeScan agreeingPage17 (mergeScan agreeingPage18 agreeingPage19)) (mergeScan agreeingPage20 (mergeScan agreeingPage21 agreeingPage22)))))

#print axioms agreeingAll

theorem fixedRows (i : Nat) (hi : i < 12548) :
    ∃ c s v z, RecordAt specs rows i c s v ∧
      Block5.lookup Block5.paragraph i = some (six c,v) ∧ table (c.1,c.2.1) = v ∧
      lines[i]? = some z ∧ Same c v z ∧
      (Applies (spec c) → ∀ j : Fin 19, z.lower j = endpoint (spec c) j.val) ∧
      Angular.Endpoints c ∧ ∃ d ∈ payload.data, d.box = c.1 ∧ Used d c.2.1 := by
  obtain ⟨c,s,v,z,h,src,e,hz,ok,ep,u⟩ := allRows i hi
  exact ⟨c,s,v,z,h,src,e,hz,ok,derived (atScan agreeingAll h.choice hz),ep,u⟩

#print axioms fixedRows
end Joint104.Base
