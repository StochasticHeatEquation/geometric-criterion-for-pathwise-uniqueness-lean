import L06PhysicalMatrixV2
import L18A21Physical

noncomputable section
namespace L18Link19
open SHEUnified.R1 Unified.Local19

theorem physical_actual : MatrixPass V19Receipt.table := V19Receipt.physical_matrix_actual

theorem raw_actual : MatrixPass Old104Adapter.oldTable := by
  rw [same_raw_table]
  exact physical_actual

theorem accepted_matrix {A : Prop}
    (f : ∀ L : Legendre19, V19Receipt.Interpret L → A ∧ MatrixPass V19Receipt.table) :
    A ∧ MatrixPass V19Receipt.table :=
  f V19Receipt.actualL V19Receipt.interpreted_actual

theorem projection_words {start m raw d basis n}
    (h : Joint104.Literal.ControlPack.Products start d raw basis n)
    (hm : m < 5) (i : Fin 55) (e : start + m = i.val) (v : Fin 22) (x : Fin 13)
    (b : Fin 19) (k : Fin 20) :
    MatrixPass V19Receipt.table ∧
      ∃ row word, raw[k.val]? = some row ∧ row[x.val*19+b.val]? = some word ∧
        Joint104.Literal.ControlPack.decode word (22*m+v.val) = V19Receipt.table i v x b k * 2^174 ∧
        (Joint104.Literal.ControlPack.decode word (22*m+v.val)).natAbs < 2^226 :=
  ⟨physical_actual,consumed_words h hm i e v x b k⟩

#print axioms physical_actual
#print axioms raw_actual
#print axioms accepted_matrix
#print axioms projection_words
end L18Link19
end
