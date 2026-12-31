import L18A21Use

noncomputable section
namespace L18Link19
open Joint104
open CertTree CertOrdered CertAmp CertStream CertConversion CertLiteral CertPaper
open Unified.Theory06 SHEUnified.R1
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1024

theorem packet_output {d : Theory01.Usage.Data} {b : Literal.Box} (eq : b.id = d.box)
    (q : Panels) (T : Net) (hx : 0 < b.nx) (hb : 0 < b.nb)
    (h : ∀ c < 15, Control.Output b (Dual.leaves d.box) (Record11.panel q).val c
      (fun k i j => T k c i j)) :
    check (b.nx-1) (b.nb-1) T (treeFor d q) := by
  rcases Old104Adapter.output_check (α:=Token) (T:=T) hx hb h with
    ⟨l,single,hit,finish⟩|⟨l,u,split0,hl,hu,finish⟩
  · rw [eq] at single hit
    simp only [treeFor,single,Bool.false_eq_true,↓reduceIte,atAddress,Nat.add_zero,hit]
    exact finish _
  · rw [eq] at split0 hl hu
    simp only [treeFor,split0,↓reduceIte,atAddress,Nat.add_zero,hl,hu]
    exact finish _ _

open Literal.ControlPack
open Literal.Nonzero

def FromDots (b : Literal.Box) (r : Literal.Local.Input) (d : Control.Data) (p : ℕ) (T : Net) :=
  ∃ start i raw basis cfg, start % 5 = 0 ∧ i < 5 ∧ p = start+i+1 ∧
    Products start d raw basis (b.nx*b.nb) ∧
    configCharges d raw basis (b.nx*b.nb) cfg ∧ Converts cfg ∧
    ∀ j < 15, ∀ a < 22, ∀ u < b.nx, ∀ k < b.nb, ∃ w ys,
      d.param.low[u*b.nb+k]? = some w ∧
      (Literal.Cardinal.encoded (Literal.Cardinal.computed (Literal.Cardinal.nodes 22)))[a]? = some ys ∧
      T a j u k = finish cfg r j (Control.amplitudeDot d (b.nx*b.nb) start i j w ys)

theorem positive_packet {d : Theory01.Usage.Data} {b : Literal.Box}
    {r : Literal.Local.Input} {s : Control.Data}
    (eq : b.id = d.box) (hx : 0 < b.nx) (hb : 0 < b.nb) (q : Fin 55)
    (h : Control.ScalarPanel b r s (Dual.leaves d.box) (q.val+1)) :
    ∃ T : Net, FromDots b r s (q.val+1) T ∧
      check (b.nx-1) (b.nb-1) T (treeFor d (some q)) := by
  obtain ⟨start,i,raw,basis,cfg,T,h0,hi,hp,prod,chg,conv,out⟩ := Old104Adapter.scalar_panel_net h
  exact ⟨T,⟨start,i,raw,basis,cfg,h0,hi,hp,prod,chg,conv,fun j hj => (out j hj).2⟩,
    packet_output eq (some q) T hx hb (fun c hc => (out c hc).1)⟩

#print axioms packet_output
#print axioms positive_packet
end L18Link19
end
