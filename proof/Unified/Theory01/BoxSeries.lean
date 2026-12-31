import Unified.Theory01.FirstBox
import Unified.Theory01.EventStream

namespace Theory01.Usage

def label (d : Data) := (d.box,d.base)

def Series (stream : List Nat) (labels : List Pair) :=
  ∃ ds, many readBox labels.length stream = some (ds,[]) ∧
    ds.map label = labels ∧ ∀ d ∈ ds, Resolved d

theorem empty : Series [] [] :=
  ⟨[],rfl,rfl,by simp⟩

/-- The step uses the suffix theorem for the *parser*, so local box
boundaries will not be fed to the final reader. -/
theorem Checked.step {xs b l tail labels} (c : Checked xs b l) (r : Series tail labels) :
    Series (xs ++ tail) ((b,l)::labels) := by
  obtain ⟨d,h,hb,hl,ok⟩ := c.sound
  obtain ⟨ds,hs,lab,res⟩ := r
  have u := stableBox h tail
  rw [List.nil_append] at u
  refine ⟨d::ds,?_,?_,?_⟩
  · rw [List.length_cons,many,u]
    simp [hs]
  · rw [List.map_cons,lab]
    simp [label,hb,hl]
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | e
    · exact ok.resolve
    · exact res _ e

def ids : List Nat := List.range' 1 8 ++ List.range' 10 27

theorem legal_ids (b : Nat) : b ∈ ids ↔ 1 ≤ b ∧ b ≤ 36 ∧ b ≠ 9 := by
  simp [ids]; omega

theorem idOrder : ids.Pairwise (· < ·) := by decide +kernel

structure Catalog (ds : List Data) : Prop where
  order : ds.map Data.box = ids
  resolved : ∀ d ∈ ds, Resolved d

theorem Catalog.unique {ds} (c : Catalog ds) {d e : Data} (hd : d ∈ ds) (he : e ∈ ds)
    (eq : d.box = e.box) : d = e := by
  have h : (ds.map Data.box).Nodup := by
    rw [c.order,List.nodup_iff_pairwise_ne]
    exact idOrder.imp (fun lt => Nat.ne_of_lt lt)
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hd
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp he
  have i' : i < (ds.map Data.box).length := by simpa using hi
  have j' : j < (ds.map Data.box).length := by simpa using hj
  have u : (ds.map Data.box)[i] = (ds.map Data.box)[j] := by
    simpa only [List.getElem_map] using eq
  have same : i = j := h.getElem_inj.mp u
  subst j
  rfl

theorem Catalog.forBox {ds} (c : Catalog ds) (b : Box) :
    ∃ d ∈ ds, d.box = b.val ∧ Resolved d ∧ ∀ e ∈ ds, e.box = b.val → e = d := by
  have m := (legal_ids b.val).mpr b.property
  rw [← c.order] at m
  obtain ⟨d,hd,e⟩ := List.mem_map.mp m
  exact ⟨d,hd,e,c.resolved d hd,fun _ hu u => c.unique hu hd (u.trans e.symm)⟩

theorem Catalog.forPanel {ds} (c : Catalog ds) (b : Box) (p : Fin 56) :
    ∃ d ∈ ds, d.box = b.val ∧ ∃ es, d.panels[p.val]? = some es ∧
      ∀ a ∈ es, ∀ q ∈ a.pairs, a.tag = 8 ∧ a.arg < 67 ∧ 0 < q.2 ∧
        ((q.1 < d.base ∧ ∃ i x s r, Hit (b.val,q.1) i x s r) ∨
         (d.base ≤ q.1 ∧ q.1-d.base < extra a.arg ∧ (b.val,q.1) ∉ Framing.keys)) := by
  obtain ⟨d,hd,e,r,_⟩ := c.forBox b
  have hi : p.val < d.panels.length := r.panels.symm ▸ p.isLt
  refine ⟨d,hd,e,d.panels[p.val],List.getElem?_eq_getElem hi,?_⟩
  rw [← e]
  exact r.uses _ (List.getElem_mem hi)

end Theory01.Usage
