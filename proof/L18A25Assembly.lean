import L18A25Lite
import Old104ConcreteParameterInput

namespace L18Link19.Delivery
open SHEUnified.R1
set_option maxHeartbeats 1200000
set_option maxRecDepth 16384
set_option exponentiation.threshold 1024

/-- Specialize the archive group's parameter_input_same and its Fin index
conversion at the unique historical origin of each original box. -/
theorem parameter_same_record (i : Fin 35) : ParameterInputs (origin i) := by
  intro r start m raw basis _ hm hr prod j hj u hu v hv w hw k
  have hp : start+m < 55 := by omega
  have h := Old104Adapter.parameter_input_same (localBox21 i)
    (origin i).hb (origin i).hr (origin i).hm (origin i).good (origin i).src prod
    ⟨u,hu⟩ ⟨v,hv⟩ ⟨m,hm⟩ k ⟨j,hj⟩ hp hw
  have e : (⟨start+m,hp⟩ : Fin 55) = r := Fin.ext (Nat.succ.inj hr).symm
  rw [e] at h
  exact h

theorem inputs_from_catalog (c : Direct.CatalogRest) : Inputs :=
  remaining_lite c parameter_same_record

theorem consume_catalog (b : Application ∧ MatrixPass V19Receipt.table)
    (c : Direct.CatalogRest) : Full :=
  consume_two_lite b c parameter_same_record

#check @parameter_same_record
#check @consume_catalog
#print axioms parameter_same_record
#print axioms inputs_from_catalog
#print axioms consume_catalog
end L18Link19.Delivery
