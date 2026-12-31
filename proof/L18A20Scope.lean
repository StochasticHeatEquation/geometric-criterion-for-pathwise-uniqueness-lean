import L18A20DataPort
import L18A20Direct

namespace L18Link19

/-- The domain is independent of all real-analysis definitions. -/
def Application : Prop :=
  ∀ (Inputs : Evidence → Type) (goal : Prop),
    (∀ a : Evidence, Support → ScalarControls → Inputs a → goal) →
    Inputs streams_direct → goal

end L18Link19
