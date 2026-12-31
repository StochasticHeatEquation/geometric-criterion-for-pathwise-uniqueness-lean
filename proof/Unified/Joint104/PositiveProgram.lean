import Unified.Joint104.CutProgram

-- Nonzero
namespace Joint104.Literal.Nonzero
open Block Lanes
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
set_option exponentiation.threshold 1024

structure Config where
  weights : List (List Nat)
  e : Int
  ma : Int
  f : Int
  mb : Int

def total (i : Nat) (vs ws : List Nat) :=
  ((vs.zip ws).map fun (p : Nat × Nat) => ((p.2:Int)-2^244)*((Block.digit p.1 i:Int)-2^230)).sum

def center (p q u n j : Nat) :=
  (Block.digit p j : Int) - (u:Int)*2^230 - 2^244*((Block.digit q j : Int) - (n:Int)*2^230)

theorem unbias {vs ws : List Nat} (i : Nat) (l : vs.length = ws.length) :
    total i vs ws =
      (Transform.terms i vs ws).sum - 2^244*(Transform.terms i vs (List.replicate vs.length 1)).sum := by
  induction vs generalizing ws with
  | nil => simp [total,Transform.terms]
  | cons a xs ih =>
    cases ws with
    | nil => simp at l
    | cons w ys =>
      have t := ih (by simpa using l : xs.length = ys.length)
      unfold total Transform.terms at *
      simp only [List.zip_cons_cons,List.map_cons,List.sum_cons,List.length_cons,
        List.replicate_succ,Int.sub_mul,Int.natCast_one,Int.one_mul,Int.mul_add] at t ⊢
      omega

theorem centered {vs ws : List Nat} (h : ∀ v ∈ vs, Bound 231 v)
    (l : vs.length = ws.length) (s : ws.sum < 2^250) (n : vs.length < 2^250)
    (j) (hj : j < 247) :
    center (dot vs ws) (dot vs (List.replicate vs.length 1)) ws.sum vs.length j =
      total j vs ws := by
  have a := (Transform.dot_exact h l s j hj).2
  have b := (Transform.dot_exact (ws:=List.replicate vs.length 1) h (by simp) (by simpa using n) j hj).2
  simp at b
  unfold center
  rw [a,b,unbias j l]
  simp
def allowance (d : Config) :=
  1+Fixed.up (22*(d.e*d.mb+d.f*d.ma+d.e*d.f)) Fixed.S

def finish (d : Config) (r : Local.Input) (j : Nat) (z : Int) :=
  Fixed.up (z/Fixed.S + allowance d) (2^186) +
  ((r.charge:Int)-r.deduction) + (if j = 0 then 1024 else 0)

def header (d : Config) (r : Local.Input) (b : Box) (l : Leaf) :=
  decide (1 < b.nx ∧ 1 < b.nb ∧ r.deduction ≤ r.charge ∧ 0 ≤ d.e ∧ 0 ≤ d.f ∧
    allowance d < 2^186 ∧ 0 < l.panel ∧ l.panel ≤ 55) &&
  r.id == b.id && b.id == l.box && l.ordinal == 0 && l.layers.length == 22 &&
  d.weights.length == 22 && d.weights.all (fun ws =>
    ws.length == 22 && decide (ws.sum < 2^250) &&
    ws.all (fun w => decide (((w:Int)-2^244).natAbs ≤ d.ma)))

def shape (d : Config) (vs : List Nat) :=
  vs.length == 22 && vs.all (small 231) &&
  vs.all (fun v => (List.range 15).all fun j =>
    decide (((Block.digit v j:Int)-2^230).natAbs ≤ d.mb))

def test (d : Config) (r : Local.Input) (b : Box) (l : Leaf) (u : Nat) (vs : List Nat) :=
  shape d vs &&
  d.weights.zipIdx.all fun p =>
    let a := dot vs p.1
    let q := dot vs (List.replicate vs.length 1)
    (List.range 15).all fun j => decide (Cut.dominates (atLayer l.layers p.2) b u j
      (finish d r j (center a q p.1.sum vs.length j)))

def Valid (d : Config) (r : Local.Input) (b : Box) (l : Leaf) (u : Nat) (vs : List Nat) :=
  shape d vs = true ∧ ∀ h (hh : h < d.weights.length), ∀ j < 15,
    Cut.dominates (atLayer l.layers h) b u j (finish d r j (total j vs d.weights[h]))

theorem valid {d r b l u vs} (a : header d r b l = true) (q : test d r b l u vs = true) :
    Valid d r b l u vs := by
  simp only [header,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at a
  simp only [test,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at q
  refine ⟨q.1,?_⟩
  intro h hh j hj
  have t := q.2 (d.weights[h],h) (by simp [List.mem_zipIdx_iff_getElem?,List.getElem?_eq_getElem hh]) j hj
  have w := a.2 _ (List.getElem_mem hh)
  have g := q.1
  simp only [shape,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at g
  rw [← centered (fun v hv => bound (by decide : 2^231 ≤ Block.B) (g.1.2 v hv))
    (g.1.1.trans w.1.1.symm) w.1.2 (by have := g.1.1; omega) j (by omega)]
  exact t
#print axioms valid
end Joint104.Literal.Nonzero

namespace Joint104.Literal.Nonzero
open Lanes
def BlockOK (d : Config) (r : Local.Input) (b : Box) (l : Leaf) (start : Nat)
    (rows : List (List Nat)) (n : Nat) :=
  rows.length = n ∧ ∀ j (hj : j < rows.length), Valid d r b l (start+j) rows[j]

theorem chunk {d r b l start rows n} (h : header d r b l = true)
    (q : (List.length rows == n && rows.zipIdx.all (fun p => test d r b l (start+p.2) p.1)) = true) :
    BlockOK d r b l start rows n := by
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at q
  refine ⟨q.1,fun j hj => valid h (q.2 (rows[j],j) ?_)⟩
  simp [List.mem_zipIdx_iff_getElem?,List.getElem?_eq_getElem hj]

theorem merge {d r b l start rows more n m}
    (a : BlockOK d r b l start rows n) (t : BlockOK d r b l (start+n) more m) :
    BlockOK d r b l start (rows ++ more) (n+m) := by
  refine ⟨by rw [List.length_append,a.1,t.1],?_⟩
  intro j hj
  by_cases h : j < rows.length
  · rw [List.getElem_append_left h]; exact a.2 _ h
  · rw [List.getElem_append_right (by omega)]
    have v := a.1
    rw [show start+j = start+n+(j-rows.length) by omega]
    exact t.2 _ (by rw [List.length_append] at hj; omega)
#print axioms chunk
#print axioms merge
end Joint104.Literal.Nonzero

-- ControlRadius
namespace Joint104.Literal.Nonzero
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def charge (r : Local.Input) (j : Nat) : Int :=
  (r.charge:Int)-r.deduction + (if j = 0 then 1024 else 0)

theorem ceiling_scaled (x : Int) :
    x ≤ Fixed.up x (2^186)*2^186 := by unfold Fixed.up; omega

theorem rounded_upper (z e : Int) :
    z+e ≤ Fixed.up (z/Fixed.S + (1+Fixed.up e Fixed.S)) (2^186) * 2^410 := by
  have t := ceiling_scaled (z/Fixed.S + (1+Fixed.up e Fixed.S))
  generalize Fixed.up (z/Fixed.S + (1+Fixed.up e Fixed.S)) (2^186) = q at *
  unfold Fixed.up Fixed.S at *
  omega

theorem upper {d : Config} {fs : List Table.Factors} (r : Local.Input) (j)
    (l : fs.length = 22)
    (h : ∀ t ∈ fs, Table.Fits d.e d.ma d.f d.mb t) :
    Table.actual fs ≤ (finish d r j (Table.dot fs) - charge r j)*2^410 := by
  have b := (Table.dot_radius h).2
  rw [l,Int.mul_comm d.ma d.f] at b
  have g : 0 ≤ d.e*d.f := by
    cases fs with
    | nil => simp at l
    | cons x xs =>
      obtain ⟨⟨_,a,b,_,e⟩,⟨_,c,f,_,i⟩⟩ := h x List.mem_cons_self
      exact Int.mul_nonneg (by omega) (by omega)
  have a := rounded_upper (Table.dot fs) (22*(d.e*d.mb+d.f*d.ma+d.e*d.f))
  have eq : finish d r j (Table.dot fs) - charge r j =
      Fixed.up (Table.dot fs/Fixed.S + allowance d) (2^186) := by
    unfold finish charge
    omega
  rw [eq,allowance]
  exact Int.le_trans (by omega) a

#print axioms upper

def productList (j : Nat) (vs ws : List Nat) :=
  (vs.zip ws).map fun p => ((p.2:Int)-2^244)*((Block.digit p.1 j:Int)-2^230)

theorem enclosed {d r b l u vs} (a : header d r b l = true)
    (h : Valid d r b l u vs) (i) (hi : i < d.weights.length) (j) (hj : j < 15)
    (fs : List Table.Factors) (e : fs.map Table.center = productList j vs d.weights[i])
    (f : ∀ t ∈ fs, Table.Fits d.e d.ma d.f d.mb t) :
    ∃ z : Int, Cut.dominates (Lanes.atLayer l.layers i) b u j z ∧
      Table.actual fs + charge r j * 2^410 ≤ z*2^410 := by
  simp only [header,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at a
  have s := h.1
  simp only [shape,Bool.and_eq_true,beq_iff_eq] at s
  have len : fs.length = 22 := by
    have t := congrArg List.length e
    simpa only [List.length_map,productList,List.length_zip,s.1.1,
      (a.2 _ (List.getElem_mem hi)).1.1,Nat.min_self] using t
  have y := upper r j len f
  rw [Table.dot,e,Int.sub_mul] at y
  refine ⟨_,h.2 i hi j hj,?_⟩
  change Table.actual fs + charge r j * 2^410 ≤
    finish d r j (productList j vs d.weights[i]).sum*2^410
  exact (show ∀ a b c : Int, a ≤ b-c → a+c ≤ b from by intros; omega) _ _ _ y
#print axioms enclosed
end Joint104.Literal.Nonzero

-- FastControl
namespace Joint104.Literal.Nonzero
open Lanes
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 1024

def wide (v j : Nat) := (v >>> (512*j)) % 2^512
def narrow (v j : Nat) := (v >>> (64*j)) % 2^64

def interpolated (v n m i k j : Nat) :=
  (n-i)*((m-k)*narrow v j+k*narrow v (15+j)) +
  i*((m-k)*narrow v (30+j)+k*narrow v (45+j))

def fast (d : Config) (r : Local.Input) (x : Nat) (b : Box) (u j p q s n : Nat) :=
  let t := interpolated x (b.nx-1) (b.nb-1) (u/b.nb) (u%b.nb) j / ((b.nx-1)*(b.nb-1))
  let debt := bias+r.charge-r.deduction+(if j = 0 then 1024 else 0)
  decide (wide p j + n*2^474 + (allowance d).toNat*2^224 + debt*2^410 <
    t*2^410 + 2^224 + s*2^230 + 2^244*wide q j)

theorem ceiling {z e w : Int} (h : z + e*2^224 < w*2^410 + 2^224) :
    Fixed.up (z/Fixed.S + e) (2^186) ≤ w := by
  have t : z/Fixed.S + e ≤ w*2^186 := by unfold Fixed.S; omega
  unfold Fixed.up
  omega

theorem rearrange (a b c d e : Int) (h : a ≤ e-(b+c+d)) : a+b+c+d ≤ e := by omega

theorem bound_finish {d} {r : Local.Input} {x b u j p q s n} (debt : r.deduction ≤ r.charge)
    (h : fast d r x b u j p q s n = true) :
    finish d r j (center p q s n j) + bias ≤
      (interpolated x (b.nx-1) (b.nb-1) (u/b.nb) (u%b.nb) j / ((b.nx-1)*(b.nb-1)) : Nat) := by
  simp only [fast,decide_eq_true_eq] at h
  unfold finish center
  rw [Block.digit_shift,Block.digit_shift]
  unfold wide at h
  generalize (p >>> (512*j)) % 2^512 = U at *
  generalize (q >>> (512*j)) % 2^512 = V at *
  generalize interpolated x (b.nx-1) (b.nb-1) (u/b.nb) (u%b.nb) j / ((b.nx-1)*(b.nb-1)) = T at *
  let D : Int := (r.charge:Int)-r.deduction+(if j = 0 then 1024 else 0)+bias
  have u : (U:Int) - s*2^230 - 2^244*((V:Int)-n*2^230) + allowance d*2^224 <
      ((T:Int)-D)*2^410 + 2^224 := by
    unfold D
    by_cases hj : j = 0 <;> simp only [hj,if_true,if_false] at h ⊢ <;> omega
  have t := ceiling u
  unfold D at t
  exact rearrange _ _ _ _ _ t

theorem lift_bound {x n m i k j} {z : Int} (hi : i ≤ n) (hk : k ≤ m)
    (h : z + bias ≤ (interpolated x n m i k j / (n*m) : Nat)) :
    (n:Int)*m*z ≤ ((n:Int)-i)*(((m:Int)-k)*value x j+k*value x (15+j))+
    i*(((m:Int)-k)*value x (30+j)+k*value x (45+j)) := by
  have t := Int.mul_le_mul_of_nonneg_right h (Int.natCast_nonneg (n*m))
  have e := Int.ofNat_le.mpr (Nat.div_mul_le_self (interpolated x n m i k j) (n*m))
  rw [Int.natCast_mul] at e
  have y := Int.le_trans t e
  unfold interpolated narrow at y
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_sub hi,Int.natCast_sub hk] at y
  unfold value
  simp only [digit_shift]
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub] at y ⊢
  simp only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at y ⊢
  omega

def quick (d : Config) (r : Local.Input) (b : Box) (l : Leaf) (u : Nat) (vs : List Nat) :=
  decide (u/b.nb ≤ b.nx-1 ∧ u%b.nb ≤ b.nb-1) && shape d vs &&
  d.weights.zipIdx.all fun p =>
    let a := Block.dot vs p.1
    let q := Block.dot vs (List.replicate vs.length 1)
    (List.range 15).all fun j => fast d r (atLayer l.layers p.2) b u j a q p.1.sum vs.length

theorem quick_sound {d r b l u vs} (a : header d r b l = true)
    (h : quick d r b l u vs = true) : test d r b l u vs = true := by
  simp only [header,Bool.and_eq_true,decide_eq_true_eq] at a
  obtain ⟨⟨⟨⟨⟨⟨⟨hn,hm,debt,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := a
  simp only [quick,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨h.1.2,?_⟩
  intro p hp j hj
  have t := lift_bound h.1.1.1 h.1.1.2 (bound_finish debt (h.2 p hp j hj))
  rw [Int.natCast_sub (by omega : 1 ≤ b.nx),Int.natCast_sub (by omega : 1 ≤ b.nb)] at t
  exact t

theorem fastChunk {d r b l start rows n} (h : header d r b l = true)
    (q : (List.length rows == n && rows.zipIdx.all (fun p => quick d r b l (start+p.2) p.1)) = true) :
    BlockOK d r b l start rows n := by
  apply chunk h
  simp only [Bool.and_eq_true,List.all_eq_true] at q ⊢
  exact ⟨q.1,fun p hp => quick_sound h (q.2 p hp)⟩
#print axioms fastChunk
end Joint104.Literal.Nonzero
