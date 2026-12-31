import V19Matrix42
import L18A21RawTable

noncomputable section
namespace L18Link19
open SHEUnified.R1 Unified.Local19

theorem matrix_for_panels (h : V19Receipt.Fast42) :
    MatrixPass Old104Adapter.oldTable := by
  rw [same_raw_table]
  exact V19Receipt.physical_matrix h

theorem matrix_from_choice {A : Prop}
    (f : ∀ L : Legendre19, V19Receipt.Interpret L → A ∧ MatrixPass V19Receipt.table)
    (h : V19Receipt.Fast42) : A ∧ MatrixPass V19Receipt.table :=
  f V19Receipt.actualL (V19Receipt.interpreted h)

theorem table_cells {start m raw d basis n}
    (fast : V19Receipt.Fast42) (h : Joint104.Literal.ControlPack.Products start d raw basis n)
    (hm : m < 5) (i : Fin 55) (e : start + m = i.val) (v : Fin 22) (x : Fin 13)
    (b : Fin 19) (k : Fin 20) :
    MatrixPass V19Receipt.table ∧
      ∃ row word, raw[k.val]? = some row ∧ row[x.val*19+b.val]? = some word ∧
        Joint104.Literal.ControlPack.decode word (22*m+v.val) = V19Receipt.table i v x b k * 2^174 ∧
        (Joint104.Literal.ControlPack.decode word (22*m+v.val)).natAbs < 2^226 :=
  ⟨V19Receipt.physical_matrix fast,consumed_words h hm i e v x b k⟩

#print axioms matrix_for_panels
#print axioms matrix_from_choice
#print axioms table_cells
end L18Link19
end
