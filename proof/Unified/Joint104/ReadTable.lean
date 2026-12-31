import Unified.Joint104.Transposed
import Unified.Joint104.TableProof

namespace Joint104.Literal.ControlPack
open Width

def Cell (start i h x b k : Nat) (raw : List (List Nat)) (ys : List Nat) :=
  ∃ row word, raw[k]? = some row ∧ row[x*19+b]? = some word ∧
    Table.panels[start+i]? = some ys ∧
    decode word (22*i+h) = Table.atIndex ys (Table.index h x b k) * 2^174

theorem sameAddress {start raw i h x b k ys} (g : Input start raw)
    (loc : Table.panels[start+i]? = some ys) (hi : i < 5)
    (hh : h < 22) (hx : x < 13) (hb : b < 19) (hk : k < 20) :
    Cell start i h x b k raw ys := by
  have size := extent g
  have lt : k < raw.length := by rw [size.1]; exact hk
  have hz := (size.2 raw[k] (List.getElem_mem lt)).1
  have col : x*19+b < raw[k].length := by omega
  refine ⟨raw[k],raw[k][x*19+b],List.getElem?_eq_getElem lt,List.getElem?_eq_getElem col,loc,?_⟩
  have e := fromRaw g hi hh lt
  rw [rawColumn_eq,loc,Option.getD_some] at e
  have t := congrArg (fun xs => xs[x*19+b]?) e
  have hr : x*19+b < (List.range 247).length := by rw [List.length_range]; omega
  simp only [readRow,List.getElem?_map,List.getElem?_eq_getElem col,
    List.getElem?_eq_getElem hr,List.getElem_range,Option.map_some,Option.some.injEq] at t
  rw [Table.index,show (h*13+x)*19+b = h*247+(x*19+b) by omega,
    show (h*247+(x*19+b))*20 = h*4940+(x*19+b)*20 by omega]
  exact t

#print axioms sameAddress
end Joint104.Literal.ControlPack
