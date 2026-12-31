import L18A21Use

noncomputable section
namespace L18Link19
open Joint104
open CertTree CertOrdered CertAmp CertStream CertConversion CertLiteral CertPaper
open Unified.Theory06 SHEUnified.R1
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1024

open Joint104.Literal
abbrev LegacyData := Theory01.Usage.Data

theorem flat_address {i j n m : ℕ} (hi : i < n) (hj : j < m) : i*m+j < n*m := by
  have h := Nat.mul_le_mul_right m (show i+1 ≤ n from hi)
  rw [Nat.succ_mul] at h
  omega

def directNet (d : Cut.Data) (r : Local.Input) (b : Box) : Net :=
  fun _ j i k => Cut.computed d r b (i*b.nb+k) j

def compactNet (d : Transform.Input) (r : Local.Input) (b : Box) : Net :=
  fun _ j i k => Transform.finish d r j
    (Transform.corrected j d.v (((d.outputs[i*b.nb+k]?).map Transform.Output.w).getD [])).sum

theorem direct_packet {d : Cut.Data} {r : Local.Input} {b : Box} {l : Lanes.Leaf}
    (hv : Cut.Valid d r b l) :
    0 < b.nx ∧ 0 < b.nb ∧
      check (b.nx-1) (b.nb-1) (directNet d r b) (oldBranch l) := by
  obtain ⟨shape,hv⟩ := hv
  simp only [Cut.shape,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at shape
  have hn : 0 < b.nx := by omega
  have hm : 0 < b.nb := by omega
  refine ⟨hn,hm,?_⟩
  apply Old104Adapter.terminal_corners (p:=0) (ord:=0) (T:=directNet d r b) (l:=l) hn hm
  intro c hc
  refine ⟨by tauto,by tauto,by tauto,by tauto,?_⟩
  intro u hu i hi j hj
  exact hv u hu _ (flat_address hi hj) c hc

theorem compact_packet {d : Transform.Input} {r : Local.Input} {b : Box} {l : Lanes.Leaf}
    (hv : Transform.Valid d r b l) :
    0 < b.nx ∧ 0 < b.nb ∧
      check (b.nx-1) (b.nb-1) (compactNet d r b) (oldBranch l) := by
  obtain ⟨hdr,_,hv⟩ := hv
  simp only [Transform.header,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hdr
  have hn : 0 < b.nx := by omega
  have hm : 0 < b.nb := by omega
  have len : d.outputs.length = b.nx*b.nb := by tauto
  refine ⟨hn,hm,?_⟩
  apply Old104Adapter.terminal_corners (p:=0) (ord:=0) (T:=compactNet d r b) (l:=l) hn hm
  intro c hc
  refine ⟨by tauto,by tauto,by tauto,by tauto,?_⟩
  intro u hu i hi j hj
  have h : i*b.nb+j < d.outputs.length := by rw [len];exact flat_address hi hj
  simp only [compactNet,List.getElem?_eq_getElem h,Option.map_some,Option.getD_some]
  exact hv _ h u hu c hc

theorem head_packet {d : LegacyData} {l : Lanes.Leaf} (hit : (Dual.leaves d.box)[0]? = some l) :
    treeFor d none = oldBranch l := by
  have eb : Parameter.bisectBeta d.box 0 = false := by
    unfold Parameter.bisectBeta
    split <;> simp
  simp only [treeFor,Record11.panel,Fin.val_zero,eb,Bool.false_eq_true,↓reduceIte]
  change (match (Dual.leaves d.box)[0]? with
          | some v => oldBranch v
          | none => .panel (fun _ _ _ _ => 0) []) = _
  rw [hit]

#print axioms flat_address
#print axioms direct_packet
#print axioms compact_packet
#print axioms head_packet
end L18Link19
end
