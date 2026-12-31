import Unified.Joint104.ScalarPanel
import Old104Subdivision

noncomputable section
namespace Old104Adapter
open CertStream CertTree CertOrdered
open Old104Semantic
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

abbrev B := Joint104.Literal.Box
abbrev L := Joint104.Literal.Lanes.Leaf
abbrev Scalar := Joint104.Literal.Parameter.Scalar

/-- The literal historical signed 60-lane decoder, no new packet values. -/
def packet (l : L) : Packet :=
  fun k x y c => Joint104.Literal.Lanes.value
    (Joint104.Literal.Lanes.atLayer l.layers k.val)
    (30*x.val+15*y.val+c.val)

theorem packet_lane (l : L) (k x y c : ℕ) (hk : k < 22)
    (hx : x < 2) (hy : y < 2) (hc : c < 15) :
    tensor (packet l) k x y c =
      Joint104.Literal.Lanes.value
        (Joint104.Literal.Lanes.atLayer l.layers k) (30*x+15*y+c) := by
  simp [tensor,packet,hk,hx,hy,hc]

theorem scalarSplit_eq (n : ℕ) (xs : List ℤ) :
    Joint104.Literal.Lanes.scalarSplit n xs = oldSplit n xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    simp only [Joint104.Literal.Lanes.scalarSplit,oldSplit,ih]
    rfl

theorem scalarChild_eq (b : B) (beta right : Bool) (T : Net) (k c i l : ℕ) :
    Joint104.Literal.Parameter.scalarChild b beta right
      (fun k i l => T k c i l) k i l =
      legacyChild b.nx b.nb beta right T k c i l := by
  unfold Joint104.Literal.Parameter.scalarChild
    Joint104.Literal.Parameter.strip Joint104.Literal.Parameter.pick
    Joint104.Literal.Parameter.size legacyChild values
  cases beta <;> cases right <;> simp only [Bool.false_eq_true,ite_false,ite_true,scalarSplit_eq]

/-- Historical Terminal for every coordinate gives the ordinary exact
    corner check on the packet decoded from the very same leaf. -/
theorem terminal_corners {b : B} {p ord : ℕ} {l : L} {T : Net}
    (hn : 0 < b.nx) (hm : 0 < b.nb)
    (h : ∀ c < 15, Joint104.Literal.Parameter.Terminal b p ord c
      (fun k i j => T k c i j) l) :
    corners (b.nx-1) (b.nb-1) T (packet l) := by
  intro k hk c hc i hi j hj
  have hi' : i < b.nx := by omega
  have hj' : j < b.nb := by omega
  have hd := (h c hc).2.2.2.2 k (by omega) i hi' j hj'
  unfold Joint104.Literal.Cut.dominates at hd
  have und : (i*b.nb+j)/b.nb = i := by
    rw [Nat.mul_comm i,Nat.mul_add_div hm,Nat.div_eq_of_lt hj',Nat.add_zero]
  have unm : (i*b.nb+j)%b.nb = j := Nat.mul_add_mod_of_lt hj'
  have ed : ((i*b.nb+j:ℕ):ℤ)/(b.nb:ℤ) = i := by exact_mod_cast und
  have em : ((i*b.nb+j:ℕ):ℤ)%(b.nb:ℤ) = j := by exact_mod_cast unm
  dsimp only at hd
  rw [ed,em] at hd
  simp only [packet_lane l k 0 0 c (by omega) (by decide) (by decide) hc,
    packet_lane l k 0 1 c (by omega) (by decide) (by decide) hc,
    packet_lane l k 1 0 c (by omega) (by decide) (by decide) hc,
    packet_lane l k 1 1 c (by omega) (by decide) (by decide) hc,
    Nat.mul_zero,Nat.zero_add,Nat.reduceAdd,mul_one,Nat.cast_sub (by omega : 1 ≤ b.nx),
    Nat.cast_sub (by omega : 1 ≤ b.nb),Nat.cast_one]
  exact hd

/-- Recover the old ScalarPanel's common actual net, using its existential
    coordinate scalars; no separate choice of table, leaves or radii. -/
theorem scalar_panel_net {b : B} {r : Joint104.Literal.Local.Input}
    {d : Joint104.Control.Data} {ls : List L} {p : ℕ}
    (h : Joint104.Control.ScalarPanel b r d ls p) :
    ∃ (start i : Nat) (raw : List (List Nat)) (basis : List Nat)
      (cfg : Joint104.Literal.Nonzero.Config) (T : Net),
      start % 5 = 0 ∧ i < 5 ∧ p = start+i+1 ∧
      Joint104.Literal.ControlPack.Products start d raw basis (b.nx*b.nb) ∧
      Joint104.Literal.ControlPack.configCharges d raw basis (b.nx*b.nb) cfg ∧
      Joint104.Literal.Nonzero.Converts cfg ∧
      ∀ j < 15, Joint104.Control.Output b ls p j (fun a u k => T a j u k) ∧
        ∀ a < 22, ∀ u < b.nx, ∀ k < b.nb, ∃ w ys,
          d.param.low[u*b.nb+k]? = some w ∧
          (Joint104.Literal.Cardinal.encoded (Joint104.Literal.Cardinal.computed
            (Joint104.Literal.Cardinal.nodes 22)))[a]? = some ys ∧
          T a j u k = Joint104.Literal.Nonzero.finish cfg r j
            (Joint104.Control.amplitudeDot d (b.nx*b.nb) start i j w ys) := by
  obtain ⟨start,i,raw,basis,cfg,h0,h1,h2,hp,hc,conv,each⟩ := h
  let T : Net := fun a j u k =>
    if hj : j<15 then Classical.choose (each j hj) a u k else 0
  refine ⟨start,i,raw,basis,cfg,T,h0,h1,h2,hp,hc,conv,?_⟩
  intro j hj
  simpa only [T,dite_eq_left hj] using Classical.choose_spec (each j hj)

#print axioms packet_lane
#print axioms scalarSplit_eq
#print axioms scalarChild_eq
#print axioms terminal_corners
#print axioms scalar_panel_net
/-- Exact old Output picks a single historic leaf or the ordered two beta
    leaves. Keep the actual leaf identity and attach any true stream tail. -/
theorem output_check {α : Type} {b : B} {ls : List L} {p : ℕ} {T : Net}
    (hn : 0 < b.nx) (hm : 0 < b.nb)
    (h : ∀ c < 15, Joint104.Control.Output b ls p c (fun k i j => T k c i j)) :
    (∃ l, Joint104.Parameter.bisectBeta b.id p = false ∧
      ls[Joint104.Control.prefixLength b.id p]? = some l ∧
      ∀ tail : List α, check (b.nx-1) (b.nb-1) T (.panel (packet l) tail)) ∨
    (∃ l u, Joint104.Parameter.bisectBeta b.id p = true ∧
      ls[Joint104.Control.prefixLength b.id p]? = some l ∧
      ls[Joint104.Control.prefixLength b.id p+1]? = some u ∧
      ∀ tail₀ tail₁ : List α,
        check (b.nx-1) (b.nb-1) T (.split .y (.panel (packet l) tail₀) (.panel (packet u) tail₁))) := by
  cases hs : Joint104.Parameter.bisectBeta b.id p with
  | false =>
    have h0 := h 0 (by decide)
    simp only [Joint104.Control.Output,hs,Bool.false_eq_true,ite_false] at h0
    obtain ⟨l,hl,_⟩ := h0
    refine Or.inl ⟨l,rfl,hl,fun tail => terminal_corners (p:=p) (ord:=0) hn hm ?_⟩
    intro j hj
    have hh := h j hj
    simp only [Joint104.Control.Output,hs,Bool.false_eq_true,ite_false] at hh
    obtain ⟨ll,hll,ht⟩ := hh
    have e := Option.some.inj (hll.symm.trans hl)
    subst ll
    exact ht
  | true =>
    have h0 := h 0 (by decide)
    simp only [Joint104.Control.Output,hs,ite_true] at h0
    obtain ⟨l,u,hl,hu,_,_⟩ := h0
    refine Or.inr ⟨l,u,rfl,hl,hu,?_⟩
    have hboth (j : ℕ) (hj : j<15) :
        Joint104.Literal.Parameter.Terminal b p 0 j
          (Joint104.Literal.Parameter.scalarChild b true false (fun k i u => T k j i u)) l ∧
        Joint104.Literal.Parameter.Terminal b p 1 j
          (Joint104.Literal.Parameter.scalarChild b true true (fun k i u => T k j i u)) u := by
      have hh := h j hj
      simp only [Joint104.Control.Output,hs,ite_true] at hh
      obtain ⟨ll,uu,hll,huu,ht,ht'⟩ := hh
      have e := Option.some.inj (hll.symm.trans hl)
      have e' := Option.some.inj (huu.symm.trans hu)
      subst ll uu
      exact ⟨ht,ht'⟩
    have he (right : Bool) (j : ℕ) :
        (fun k i u => legacyChild b.nx b.nb true right T k j i u) =
          Joint104.Literal.Parameter.scalarChild b true right (fun k i u => T k j i u) := by
      funext k i u
      exact (scalarChild_eq b true right T k j i u).symm
    have hL : corners (b.nx-1) (b.nb-1) (legacyChild b.nx b.nb true false T) (packet l) := by
      apply terminal_corners hn hm (p:=p) (ord:=0)
      intro j hj
      rw [he false j]
      exact (hboth j hj).1
    have hU : corners (b.nx-1) (b.nb-1) (legacyChild b.nx b.nb true true T) (packet u) := by
      apply terminal_corners hn hm (p:=p) (ord:=1)
      intro j hj
      rw [he true j]
      exact (hboth j hj).2
    have ex : b.nx-1+1=b.nx := by omega
    have ey : b.nb-1+1=b.nb := by omega
    intro tail₀ tail₁
    exact beta_pair_check (b.nx-1) (b.nb-1) T (packet l) (packet u) tail₀ tail₁
      (by simpa only [ex,ey] using hL) (by simpa only [ex,ey] using hU)

#print axioms output_check
end Old104Adapter