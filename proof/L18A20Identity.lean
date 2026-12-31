import L18A20Instance
import L18A20Direct

namespace L18Link19
theorem same_projected_stream :
    streams_direct = extract Joint104.joint104 := rfl
theorem same_projected_support :
    support_direct = get_support Joint104.joint104 := rfl
theorem original_fields :
    Evidence ∧ Support ∧ ScalarControls :=
  ⟨extract Joint104.joint104,get_support Joint104.joint104,narrow (get_controls Joint104.joint104)⟩
#print axioms same_projected_stream
#print axioms same_projected_support
#print axioms original_fields
end L18Link19
