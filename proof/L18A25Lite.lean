import L18A22Finish
import L06TangentLiteActual
import L18A25ZeroActual

namespace L18Link19.Delivery
open SHEUnified.R1

theorem remaining_lite (c : Direct.CatalogRest)
    (p : ∀ i : Fin 35, ParameterInputs (origin i)) : Inputs :=
  ⟨c, Direct.tangentRows_actual, fun i => actual_zero_inputs (origin i), p⟩

theorem consume_two_lite (b : Application ∧ MatrixPass V19Receipt.table)
    (c : Direct.CatalogRest)
    (p : ∀ i : Fin 35, ParameterInputs (origin i)) : Full :=
  finish b (remaining_lite c p)

#check @consume_two_lite
#print axioms remaining_lite
#print axioms consume_two_lite
end L18Link19.Delivery
