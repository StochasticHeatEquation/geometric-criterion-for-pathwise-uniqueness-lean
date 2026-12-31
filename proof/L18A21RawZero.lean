import L18A21Adjustment

noncomputable section
namespace L18Link19
open Joint104
open CertTree CertOrdered CertAmp CertStream CertConversion CertLiteral CertPaper
open Unified.Theory06 SHEUnified.R1
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1024

open CertBoxes CertZero CertBatch CertDisc CertDot Literal
open Unified.Local19

def zeroHeight (i : Fin 35) (j : ℕ) : ℕ → ℕ → ℝ :=
  let g := localBox21 i
  convert2 g.U g.V (fun a l => CertStream.row (box i) j 0 (g.U.point a) (g.V.point l))

def positiveHeight (i : Fin 35) (r : Fin 55) (j : ℕ) : ℕ → ℕ → ℕ → ℝ :=
  let g := localBox21 i
  convert3 (positivePanel r) g.U g.V (samples (box i) V19Receipt.table j r g.U g.V)

def rawDirect {i : Fin 35} (o : Origin i) (z : Cut.Data) (u v j : ℕ) :=
  let a := Cut.atD z.a (u*o.b.nb+v) []
  let b := Cut.atD z.b j []
  Cell.mk (Cut.dot a b / Fixed.S) (Cut.radius z (o.b.nx*o.b.nb))

def rawCompact {i : Fin 35} (o : Origin i) (z : Transform.Input) (u v j : ℕ) :=
  let w := ((z.outputs[u*o.b.nb+v]?).map Transform.Output.w).getD []
  Cell.mk ((Transform.corrected j z.v w).sum/Fixed.S) (Transform.allowance z)

structure ZeroInputs {i : Fin 35} (o : Origin i) : Prop where
  direct : ∀ z, Cardinal.uncompressed z = Cardinal.expected o.b →
    Control.Origin o.row o.r o.b (Control.direct z) → Cut.Valid z o.r o.b o.l →
    Bernstein.chargeAtZero o.row = some z.extra →
    ∀ j < 15, ∀ u < o.b.nx, ∀ v < o.b.nb,
      Holds (rawDirect o z u v j) (zeroHeight i j u v)
  compact : ∀ z, Cardinal.unpack z = Cardinal.expected o.b →
    Control.Origin o.row o.r o.b (Control.compact z) → Transform.Valid z o.r o.b o.l →
    Bernstein.chargeAtZero o.row = some z.extra →
    ∀ j < 15, ∀ u < o.b.nx, ∀ v < o.b.nb,
      Holds (rawCompact o z u v j) (zeroHeight i j u v)

theorem cell_indices {i : Fin 35} (o : Origin i) {u v : ℕ}
    (hu : u ≤ (localBox21 i).U.n-1) (hv : v ≤ (localBox21 i).V.n-1) :
    u < o.b.nx ∧ v < o.b.nb := by
  obtain ⟨hn,hm,_⟩ := actual_zero (d := datum i) o.first o.hv
  obtain ⟨hx,hy,_⟩ := locked_adjust o
  omega

theorem upper_zero {i : Fin 35} (o : Origin i) (h : ZeroInputs o) {T : Net}
    (src : ComesFrom o none T) : majorant i none T := by
  intro j hj
  constructor
  intro k hk u hu v hv
  obtain ⟨hu',hv'⟩ := cell_indices o hu hv
  have eq := (locked_adjust o).2.2
  rcases src with ⟨z,a,b,c,d,rfl⟩ | ⟨z,a,b,c,d,rfl⟩
  · have he := h.direct z a b c d j hj u hu' v hv'
    exact Old104Semantic.old_finish_upper (j:=j) he eq (locked_zero o d j hj)
  · have he := h.compact z a b c d j hj u hu' v hv'
    exact Old104Semantic.old_finish_upper (j:=j) he eq (locked_zero o d j hj)

#print axioms cell_indices
#print axioms upper_zero
end L18Link19
end
