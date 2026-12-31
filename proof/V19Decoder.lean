import V19SelectedStrict
import Unified.Joint104.ControlTable

noncomputable section
namespace V19Receipt
open Joint104 Joint104.Literal
set_option exponentiation.threshold 512
set_option maxHeartbeats 500000

theorem table_at (i : Fin 55) (v : Fin 22) (x : Fin 13) (b : Fin 19) (k : Fin 20) :
    table i v x b k = Table.atIndex (Table.panels[i.val]?.getD [])
      (v.val*4940+(x.val*19+b.val)*20+k.val) := by
  unfold table Table.index
  congr 1
  omega

theorem raw_cap (i : Fin 55) (v : Fin 22) (x : Fin 13) (b : Fin 19) (k : Fin 20) :
    (table i v x b k * 2^174).natAbs < 2^226 := by
  rw [Int.natAbs_mul,Int.natAbs_pow]
  have h := Nat.mul_lt_mul_of_pos_right (small_table selected i v x b k)
    (by positivity : 0 < (2:ℕ)^174)
  exact h

theorem raw_zero {start q : ℕ} {raw : List (List ℕ)}
    {i : Fin 55} (e : start+q = i.val) (v : Fin 22) (x : Fin 13)
    (b : Fin 19) (k : Fin 20) (h : Control.Consumed start q raw) :
    ∃ row word, raw[k.val]? = some row ∧ row[x.val*19+b.val]? = some word ∧
      ControlPack.decode word (22*q+v.val) = table i v x b k * 2^174 ∧
      (ControlPack.decode word (22*q+v.val)).natAbs < 2^226 := by
  obtain ⟨_,_,_,_,_,c,_⟩ := h v x b k
  obtain ⟨r,w,u,t,s⟩ := cell e v x b k c
  exact ⟨r,w,u,t,s,by rw [s]; exact raw_cap i v x b k⟩

#check table_at
#check raw_zero
#print axioms table_at
#print axioms raw_cap
#print axioms raw_zero
end V19Receipt
