import Unified.Joint104.DeckGrid32
import Unified.Joint104.DeckExps90
import Unified.Joint104.DeckExps91
import Unified.Joint104.DeckExps92
import Unified.Joint104.DeckExps93
import Unified.Joint104.DeckExps94
import Unified.Joint104.DeckExps95
import Unified.Joint104.DeckExps96
import Unified.Joint104.DeckExps97
import Unified.Joint104.DeckExps98
import Unified.Joint104.DeckExps99
import Unified.Joint104.DeckExps100
import Unified.Joint104.DeckExps101
import Unified.Joint104.DeckExps102
import Unified.Joint104.DeckExps103
import Unified.Joint104.DeckExps104
import Unified.Joint104.DeckExps105
import Unified.Joint104.DeckExps106
import Unified.Joint104.DeckExps107
import Unified.Joint104.DeckExps108
import Unified.Joint104.DeckExps109
import Unified.Joint104.DeckExps110
import Unified.Joint104.DeckExps111
import Unified.Joint104.DeckExps112
import Unified.Joint104.DeckExps113
import Unified.Joint104.DeckExps114

-- Upstream/Exponents
namespace Joint104.Literal.Upstream
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
open Fixed
theorem mergeExp {a b : List Nat} {es fs}
    (x : exponentCheck (a.flatMap times) es = true)
    (y : exponentCheck (b.flatMap times) fs = true) :
    exponentCheck ((a ++ b).flatMap times) (es ++ fs) = true := by
  rw [List.flatMap_append]; exact appendExp x y
def e475 := e90 ++ e91 ++ e92 ++ e93 ++ e94 ++ e95 ++ e96 ++ e97 ++ e98 ++ e99 ++ e100 ++ e101 ++ e102 ++ e103 ++ e104 ++ e105 ++ e106 ++ e107 ++ e108 ++ e109 ++ e110 ++ e111 ++ e112 ++ e113 ++ e114
def exps := e32 ++ e475
theorem residualExp : exponentCheck (([90] ++ [91] ++ [92] ++ [93] ++ [94] ++ [95] ++ [96] ++ [97] ++ [98] ++ [99] ++ [100] ++ [101] ++ [102] ++ [103] ++ [104] ++ [105] ++ [106] ++ [107] ++ [108] ++ [109] ++ [110] ++ [111] ++ [112] ++ [113] ++ [114] : List Nat).flatMap times) e475 = true :=
  mergeExp (mergeExp (mergeExp (mergeExp (mergeExp (mergeExp (mergeExp (mergeExp (mergeExp (mergeExp (mergeExp (mergeExp (mergeExp (mergeExp (mergeExp (mergeExp (mergeExp (mergeExp (mergeExp (mergeExp (mergeExp (mergeExp (mergeExp (mergeExp (tail90) tail91) tail92) tail93) tail94) tail95) tail96) tail97) tail98) tail99) tail100) tail101) tail102) tail103) tail104) tail105) tail106) tail107) tail108) tail109) tail110) tail111) tail112) tail113) tail114
theorem computedExp : exponentCheck times507 exps = true :=
  wholeExp valid32 heads (by decide +kernel) residualExp
theorem exponentDeck : exps.length = 507 ∧ times507.map Trans.expGrid = exps ∧
    ∀ x ∈ times507, 0 < x.lo ∧ x.lo ≤ x.hi ∧ Trans.halvings x.lo ≤ 20 ∧ Trans.halvings x.hi ≤ 20 :=
  ⟨rfl,(exponentValues computedExp).2,(exponentValues computedExp).1⟩
#print axioms exponentDeck
end Joint104.Literal.Upstream
