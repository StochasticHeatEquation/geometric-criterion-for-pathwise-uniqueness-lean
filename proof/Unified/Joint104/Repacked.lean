import Unified.Joint104.RunPanel

namespace Joint104.Literal.ControlPack
open Control Block
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 1024

private theorem repackHead (z a : Nat) (zs : List Nat) :
    repack (z :: zs) a = digit z a + B * repack zs a := by
  change ((z >>> (512*a)) % 2^512) + (repack zs a <<< 512) = _
  rw [digit_shift,Nat.shiftLeft_eq,Nat.mul_comm (repack zs a)]
  rfl

theorem repackAt (zs : List Nat) (a j : Nat) (h : j < zs.length) :
    digit (repack zs a) j = digit (zs[j]?.getD 0) a := by
  have pos : 0 < B := by decide
  induction zs generalizing j with
  | nil => simp at h
  | cons z zs ih =>
    have lim : digit z a < B := Nat.mod_lt _ pos
    rw [repackHead]
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.getD_some]
      change (digit z a + B * repack zs a) / B^0 % B = digit z a
      rw [Nat.pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lim]
    | succ j =>
      rw [nextDigit,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt lim,Nat.zero_add,
        List.getElem?_cons_succ]
      exact ih j (Nat.lt_of_succ_lt_succ h)

theorem repackRow {zs : List Nat} (hl : zs.length = 15) (i : Nat) :
    crossed i zs ((List.range 22).map (fun h => repack zs (22*i+h))) = true := by
  simp only [crossed, Bool.and_eq_true,List.length_map,List.length_range,beq_iff_eq,
    List.all_eq_true,List.mem_range]
  refine ⟨⟨trivial,hl⟩,?_⟩
  intro h hh j hj
  have lt : h < (List.range 22).length := by simpa only [List.length_range] using hh
  simp only [List.getElem?_map,List.getElem?_eq_getElem lt,List.getElem_range,Option.map_some,
    Option.getD_some]
  exact repackAt zs _ j (by omega)

/-- Generated fields need no second numerical pass to compare the transposition
with itself. The proof reads every lane at its actual coordinate. -/
theorem candidateGrid {d : Data} {n : Nat} (size : d.param.low.length = n)
    (raw basis i) : sameGrid d raw basis n i (candidate d raw basis n i) = true := by
  simp only [sameGrid,candidate,converted,List.length_map, Bool.and_eq_true,beq_iff_eq]
  refine ⟨⟨size,size⟩,List.all_eq_true.mpr ?_⟩
  intro pair hp
  obtain ⟨u,hu,rfl⟩ := List.mem_iff_getElem.mp hp
  simp only [List.getElem_zip,List.getElem_map]
  exact repackRow (by simp only [collected,List.length_map,List.length_range]) i

def quickCross (i : Nat) (out v : List Nat) :=
  v.length == 22 && out.length == 15 &&
  (List.range 22).all fun h => (List.range 15).all fun j =>
    ((v[h]?.getD 0 >>> (512*j)) % 2^512) == ((out[j]?.getD 0 >>> (512*(22*i+h))) % 2^512)

theorem fastGrid (d raw basis n i rows) :
    sameGrid d raw basis n i rows =
      (rows.length == n && (converted d raw basis n).length == n &&
        (rows.zip (converted d raw basis n)).all (fun r => quickCross i r.2 r.1)) := by
  simp only [sameGrid,crossed,quickCross,digit_shift]

#print axioms candidateGrid
#print axioms fastGrid
end Joint104.Literal.ControlPack
