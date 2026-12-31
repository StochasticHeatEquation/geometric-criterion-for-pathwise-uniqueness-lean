import L18A20Extract

namespace L18Link19
/-- All stream and residual fields are projected from the same frozen proof. -/
theorem frozen_evidence : Evidence := extract Joint104.joint104

theorem consume_frozen {P : Prop} (k : Evidence → P) : P :=
  apply_evidence Joint104.joint104 k

#print axioms frozen_evidence
#print axioms consume_frozen
end L18Link19
