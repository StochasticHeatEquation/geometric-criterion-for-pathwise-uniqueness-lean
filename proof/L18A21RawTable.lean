import V19Decoder
import Old104ConcreteRawTable
noncomputable section
namespace L18Link19
open Joint104 Joint104.Literal
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

theorem same_raw_table : Old104Adapter.oldTable = V19Receipt.table := by
  funext i v x b k
  exact (V19Receipt.table_at i v x b k).symm

theorem consumed_words {start m raw d basis n}
    (h : ControlPack.Products start d raw basis n) (hm : m < 5)
    (i : Fin 55) (e : start + m = i.val) (v : Fin 22) (x : Fin 13)
    (b : Fin 19) (k : Fin 20) :
    ∃ row word, raw[k.val]? = some row ∧ row[x.val*19+b.val]? = some word ∧
      ControlPack.decode word (22*m+v.val) = V19Receipt.table i v x b k * 2^174 ∧
      (ControlPack.decode word (22*m+v.val)).natAbs < 2^226 :=
  V19Receipt.raw_zero e v x b k (Control.consumed h.table hm (by omega))

#print axioms same_raw_table
#print axioms consumed_words
end L18Link19
end
