import L18A20DataPort
import L18A20ScalarOrigin

namespace L18Link19

theorem acceptance_data (a : Joint104.Acceptance) : DataSet :=
  ⟨extract a,get_support a,narrow (get_controls a)⟩

theorem oldData : DataSet := acceptance_data Joint104.joint104
theorem oldPort : DataPort := fun {_} k => from_frozen k

theorem instantiate_original {goal : Prop}
    (consumer : DataSet → goal) : goal :=
  consumer (acceptance_data Joint104.joint104)

#print axioms acceptance_data
#print axioms oldData
#print axioms oldPort
#print axioms instantiate_original
end L18Link19
