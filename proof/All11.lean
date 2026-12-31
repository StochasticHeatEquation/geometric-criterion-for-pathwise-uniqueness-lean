import Projection11
open CertBoxes CertBatch CertTree CertStream CertOrdered CertPaper CertDisc CertConversion SHEUnified.R1 Unified.Local19 Unified.Theory06
noncomputable section
namespace Record11
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
variable {S : Theory01.Field → Prop} (w : Theory01.Record S)

variable {n : ℕ} (hn : n < 35) (q : LocalBox (box n))
variable {D : TableArray ℤ} {α : Type}

def pass (valid : n < 35) (D : TableArray ℤ) (trees : Panels → Branch α) :=
  let a := fromMatrices (Guard10.actual q D valid)
  check (q.U.n-1) (q.V.n-1) (root0 a) (trees none) ∧
  ∀ g r, check (q.U.n-1) (q.V.n-1) (root a g r) (trees (some (addr5 g r)))

theorem all_controls (ht : TableTest D) (trees : Panels → Branch α)
    (hc : pass q hn D trees)
    {x β : ℝ} (h : CertSign.InBox (box n) x β) (s : Panels) {v : ℝ} (hv : v ∈ rangeV s) :
    (∃ A u z, AtLeaf (tree (trees s)) (localPt q.U x) (localPt q.V β) A u z) ∧
    ∀ A u z, AtLeaf (tree (trees s)) (localPt q.U x) (localPt q.V β) A u z →
      ∀ j < 15, CertStream.row (box n) j v x β + (if j = 0 then 1/2^28 else 0) ≤
        poly A (unitV s v) u z j / 2^38 :=
  CertPaper.controls hn q ht trees ⟨Guard10.actual q D hn,hc⟩ h s hv

theorem exact_tests (all : ∀ t, S (.table t)) (ok : Packet → List T → Prop)
    (trees : Panels → Branch T) :
    tests w hn q all ok trees ↔ source w (validBox n hn) ok trees ∧ pass q hn (table w all) trees := by
  simp only [tests,pass,Guard10.complete_scan]

theorem tab_onto (t : Theory01.TableIndex) : ∃ r k j l i, tabAddr r k j l i = t := by
  rcases t with ⟨⟨p,h⟩,k,j,l,i⟩
  refine ⟨⟨p-1,by omega⟩,k,j,l,i,?_⟩
  unfold tabAddr
  simp only [Nat.sub_add_cancel h.1]

theorem panel_onto (t : Theory01.Panel) : ∃ s, panel s = t := by
  by_cases h : t.val = 0
  · exact ⟨none,Fin.ext h.symm⟩
  exact ⟨some ⟨t.val-1,by omega⟩,Fin.ext (Nat.sub_add_cancel (by omega))⟩

theorem box_onto (t : Theory01.Box) : ∃ n, ∃ hn : n < 35, validBox n hn = t := by
  rcases t with ⟨k,h1,h2,h3⟩
  interval_cases k
  · exact ⟨0,by decide,rfl⟩
  · exact ⟨1,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  · exact ⟨3,by decide,rfl⟩
  · exact ⟨4,by decide,rfl⟩
  · exact ⟨5,by decide,rfl⟩
  · exact ⟨6,by decide,rfl⟩
  · exact ⟨7,by decide,rfl⟩
  · contradiction
  · exact ⟨8,by decide,rfl⟩
  · exact ⟨9,by decide,rfl⟩
  · exact ⟨10,by decide,rfl⟩
  · exact ⟨11,by decide,rfl⟩
  · exact ⟨12,by decide,rfl⟩
  · exact ⟨13,by decide,rfl⟩
  · exact ⟨14,by decide,rfl⟩
  · exact ⟨15,by decide,rfl⟩
  · exact ⟨16,by decide,rfl⟩
  · exact ⟨17,by decide,rfl⟩
  · exact ⟨18,by decide,rfl⟩
  · exact ⟨19,by decide,rfl⟩
  · exact ⟨20,by decide,rfl⟩
  · exact ⟨21,by decide,rfl⟩
  · exact ⟨22,by decide,rfl⟩
  · exact ⟨23,by decide,rfl⟩
  · exact ⟨24,by decide,rfl⟩
  · exact ⟨25,by decide,rfl⟩
  · exact ⟨26,by decide,rfl⟩
  · exact ⟨27,by decide,rfl⟩
  · exact ⟨28,by decide,rfl⟩
  · exact ⟨29,by decide,rfl⟩
  · exact ⟨30,by decide,rfl⟩
  · exact ⟨31,by decide,rfl⟩
  · exact ⟨32,by decide,rfl⟩
  · exact ⟨33,by decide,rfl⟩
  · exact ⟨34,by decide,rfl⟩
#check all_controls
#print axioms all_controls
#print axioms exact_tests
#print axioms tab_onto
#print axioms panel_onto
#print axioms box_onto
end Record11
