import L18A20Plan
import L18A20Same

noncomputable section
namespace L18Link19
open Joint104
open Theory01.Usage Theory01.Framing
open Unified.Local19
open Unified.Theory07.Grid.Fixed Unified.Theory07.Grid
open CertBoxes CertPaper CertOrdered CertAmp
open Unified.Theory06
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

open Joint104.Literal.Lanes (Leaf)
open CertTree SHEUnified.R1 CertConversion CertLiteral

def slots (b p : ℕ) :=
  if Parameter.bisectBeta b p then [(b,p,0),(b,p,1)] else [(b,p,0)]

theorem range_loc {p n : ℕ} (h : p < n) :
    ∃ t, List.range n = List.range p ++ p::t := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ]
    by_cases e : p = n
    · subst p;exact ⟨[],rfl⟩
    obtain ⟨t,eq⟩ := ih (by omega)
    exact ⟨t ++ [n],by rw [eq,List.append_assoc,List.cons_append]⟩

theorem address_old {d : Data} (st : Dual.Stream d) {p o : ℕ} (hp : p < 56)
    (ho : o = 0 ∨ (o = 1 ∧ Parameter.bisectBeta d.box p = true)) :
    ∃ l, (Dual.leaves d.box)[Control.prefixLength d.box p+o]? = some l ∧
      (l.box,l.panel,l.ordinal) = (d.box,p,o) := by
  obtain ⟨t,eq⟩ := range_loc hp
  let s := (List.range p).flatMap (slots d.box)
  have h : Parameter.addresses d.box = s ++ slots d.box p ++ t.flatMap (slots d.box) := by
    change (List.range 56).flatMap (slots d.box) = _
    rw [eq,List.flatMap_append,List.flatMap_cons,List.append_assoc]
  have hit : (Parameter.addresses d.box)[s.length+o]? = some (d.box,p,o) := by
    rw [h,List.append_assoc,List.getElem?_append_right (by omega : s.length ≤ s.length+o),
      Nat.add_sub_cancel_left]
    rcases ho with rfl | ⟨rfl,b⟩
    · unfold slots;split <;> rfl
    · rw [slots,ite_eq_left b];rfl
  rw [← st.order.2, List.getElem?_map] at hit
  exact Option.map_eq_some_iff.mp hit

def oldBranch (l : Leaf) : Branch Token :=
  .panel (Old104Adapter.packet l) (emit19 l.plan (CertStream.tensor (Old104Adapter.packet l)))

theorem branch_eq (l : Leaf) : oldBranch l = Direct.literalBranch l := by
  unfold oldBranch Direct.literalBranch
  rw [same_packet]

def atAddress (d : Data) (p o : ℕ) : Branch Token :=
  match (Dual.leaves d.box)[Control.prefixLength d.box p+o]? with
  | some l => oldBranch l
  | none => .panel (fun _ _ _ _ => 0) []

def treeFor (d : Data) (q : Panels) : Branch Token :=
  let p := (Record11.panel q).val
  if Parameter.bisectBeta d.box p then
    .split .y (atAddress d p 0) (atAddress d p 1)
  else atAddress d p 0

theorem actual_at {d : Data} (st : Dual.Stream d) {p o : ℕ} (hp : p < 56)
    (ho : o = 0 ∨ (o = 1 ∧ Parameter.bisectBeta d.box p = true)) :
    Direct.actualLeaf d p o (atAddress d p o) := by
  obtain ⟨l,h,eq⟩ := address_old st hp ho
  have cut := leaf_cuts st (List.mem_of_getElem? h)
  obtain ⟨_,e⟩ := Prod.mk.inj eq
  obtain ⟨ep,eo⟩ := Prod.mk.inj e
  rw [ep,eo] at cut
  exact ⟨l,h,eq,by rw [atAddress,h];exact branch_eq l,cut⟩

theorem addresses {d : Data} (st : Dual.Stream d) (q : Panels) :
    Direct.actualPanel d q (treeFor d q) := by
  have h := (Record11.panel q).isLt
  unfold Direct.actualPanel treeFor
  dsimp only
  split
  · rename_i b
    exact ⟨_,_,rfl,actual_at st h (.inl rfl),actual_at st h (.inr ⟨rfl,b⟩)⟩
  · exact actual_at st h (.inl rfl)

theorem to_leaf {a : Evidence} {d : Data} (hd : d ∈ payload.data)
    {p o : ℕ} {b : Branch Token} (h : Direct.actualLeaf d p o b) : LeafAt a d p o b := by
  obtain ⟨l,loc,atAddr,rfl,read⟩ := h
  exact ⟨l,literalPacket l,loc,atAddr,rfl,
    Direct.parseRoot a hd l (List.mem_of_getElem? loc) read⟩

theorem literal_contents (a : Evidence) {d : Data} (hd : d ∈ payload.data) (q : Panels) :
    Nonempty (L29Dual.Contents (bands19 a) (base d) (treeFor d q)) := by
  have h := addresses (a.streams d hd) q
  refine makePanel (a:=a) (q:=q) hd ?_
  unfold PanelAt
  unfold Direct.actualPanel at h
  dsimp only at h ⊢
  split at h
  · rename_i b
    rw [ite_eq_left b]
    obtain ⟨l,r,eq,hl,hr⟩ := h
    exact ⟨l,r,eq,to_leaf hd hl,to_leaf hd hr⟩
  · rename_i b
    rw [ite_eq_right b]
    exact to_leaf hd h

#print axioms range_loc
#print axioms address_old
#print axioms branch_eq
#print axioms actual_at
#print axioms addresses
#print axioms to_leaf
#print axioms literal_contents
end L18Link19
end
