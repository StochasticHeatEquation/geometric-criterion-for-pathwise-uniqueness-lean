import L18A20ControlPort
import L18A20SupportOrigin

namespace L18Link19

theorem get_controls (a : Joint104.Acceptance) : Controls := ⟨a.controls⟩
theorem frozen_controls : Controls := get_controls Joint104.joint104

theorem consume_same_record {P : Prop}
    (k : Evidence → Support → Controls → P) : P :=
  k (extract Joint104.joint104) (get_support Joint104.joint104)
    (get_controls Joint104.joint104)

#print axioms get_controls
#print axioms frozen_controls
#print axioms consume_same_record

end L18Link19
