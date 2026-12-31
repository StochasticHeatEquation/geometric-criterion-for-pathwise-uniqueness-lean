import L18A20Port
import Unified.Joint104.BoxBinding
import Unified.Joint104.ScalarPanel

namespace L18Link19
open Joint104 Joint104.Control Joint104.Literal
set_option maxRecDepth 65536

def ScalarRecord (i : Nat) (d : Theory01.Usage.Data) :=
  ∃ b r row s l,
    boxes[i]? = some b ∧ Local.inputs[i]? = some r ∧ Bernstein.rows[i]? = some row ∧
    b.id = d.box ∧ Bernstein.Good row r b ∧ Source r row b s ∧
    (Dual.leaves d.box)[0]? = some l ∧ ZeroVerified row r b l ∧ Literal.Lanes.Result l ∧
    (∀ p, 0 < p → p ≤ 55 → PositivePanel b r s (Dual.leaves d.box) p ∧
      ScalarPanel b r s (Dual.leaves d.box) p) ∧
    Dual.Stream d


structure ScalarControls : Prop where
  controls : ∀ i d, payload.data[i]? = some d → ScalarRecord i d
end L18Link19
