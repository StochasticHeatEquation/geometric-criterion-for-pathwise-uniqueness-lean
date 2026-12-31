import L18A20ScalarPort
import L18A20Support

namespace L18Link19
def DataPort : Prop := ∀ {P : Prop}, (Evidence → Support → ScalarControls → P) → P

def DataSet : Prop := Evidence ∧ Support ∧ ScalarControls

theorem get_data (v : DataPort) : DataSet := v (fun a s c => ⟨a,s,c⟩)
#print axioms get_data
end L18Link19
