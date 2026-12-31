import Dictionary9
import Shape8
import Rules4

noncomputable section
namespace L29Dual
open L29Rows (IntegerRow)
open Unified.Theory06 Unified.Local19 CertBoxes CertPaper CertAmp CertOrdered SHEUnified.R1
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

structure Band where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  extra : List IntegerRow
  hb : 0 < b
  ord : if d = 0 then c = 0 else a*d < c*b
  valid : MatrixPass a b c d extra

variable (D : List Band) (base : List IntegerRow)

structure Ref where
  idx : Fin D.length
  pairs : Pairs (base ++ (D.get idx).extra)

inductive Reads (drop : Bool) (r : IRow) : ℕ → ℕ → List (Ref D base) → Prop where
  | stop : Reads drop r 0 0 []
  | step {u v : ℕ} {rest} (e : Ref D base)
      (hv : 0 < v) (eq : (D.get e.idx).a*v = u*(D.get e.idx).b)
      (test : Packed.Affine (D.get e.idx).a (D.get e.idx).b (D.get e.idx).c (D.get e.idx).d
         (residualI (drift drop r) e.pairs))
      (next : Reads drop r (D.get e.idx).c (D.get e.idx).d rest) :
      Reads drop r u v (e::rest)

variable {D base}
theorem reads_ok {drop r u v es} (h : Reads D base drop r u v es) :
    PassChain base drop r u v := by
  induction h with
  | stop => exact .stop
  | step e hv eq test _ ih =>
    exact .step _ e.pairs hv (D.get e.idx).hb eq (D.get e.idx).ord (D.get e.idx).valid test ih

variable (D base)
structure LineData (d : Bool) (r : IRow) where
  events : List (Ref D base)
  neg : ∀ j ∈ [2,3,13,14], r j < 0
  read : Reads D base d r 0 1 events

structure GroupData (n : ℕ) (A : Tensor) where
  drop : Bool
  flag : drop = true ↔ ∃ k ≤ n, ∃ i ≤ 1, ∃ j ≤ 1, 0 ≤ A k i j 4
  payload : ∀ k : Fin (n+1), ∀ i j : Fin 2, LineData D base drop (A k i j)

inductive Nodes : Tensor → List Token → Type where
  | full {A} : GroupData D base 21 A → Nodes A (.full :: terminal (lines 21 A))
  | chord {A} : GroupData D base 1 (lifted A) → Nodes A (.chord :: terminal (lines 1 (lifted A)))
  | split {A l r} : Nodes (halfLo A) l → Nodes (halfHi A) r →
      Nodes A (.split :: (l ++ r))

inductive EndData : Tensor → List Token → Type where
  | maximum {A d} : (d = true ↔ 0 ≤ greatest A 4) →
      LineData D base d (greatest A) →
      EndData A (.maximum :: terminal [greatest A])
  | other {A t} : Nodes D base A t → EndData A t

def Contents : Branch Token → Type
  | .panel p a => EndData D base (CertStream.tensor p) a
  | .split _ l r => Contents l × Contents r

variable {D base}
theorem groups {n A} (g : GroupData D base n A) : GroupPass base n A := by
  refine ⟨g.drop,g.flag,?_⟩
  intro k hk i hi j hj
  have t := g.payload ⟨k,by omega⟩ ⟨i,by omega⟩ ⟨j,by omega⟩
  exact ⟨t.neg,reads_ok t.read⟩

theorem nodes {A ts} (g : Nodes D base A ts) : Sub base A ts := by
  induction g with
  | full h => exact .full (groups h)
  | chord h => exact .chord (groups h)
  | split _ _ l r => exact .split l r

theorem residual {t} (h : Contents D base t) : Residual base t := by
  induction t with
  | panel p a =>
    rw [Contents] at h
    rw [Residual]
    cases h with
    | maximum f g => exact .maximum f ⟨g.neg,reads_ok g.read⟩
    | other g => exact .other (nodes g)
  | split d l r il ir =>
    rw [Contents] at h
    exact ⟨il h.1,ir h.2⟩

structure Local (angles : L29Rows.Angles) (bands : List Band) (T : TableArray ℤ) (i : Fin 35) where
  base : List IntegerRow
  specs : ∀ k : Fin base.length, L29Rows.IndexedRow angles (L29Rows.bottom i)
    (L29Rows.top i) (base.get k)
  localBox : CertDisc.LocalBox (box i)
  trees : Panels → Branch Token
  controls : ControlTest localBox T trees
  payload : ∀ q, Contents bands base (trees q)

structure JointRecord where
  table : TableArray ℤ
  tablePass : TableTest table
  angles : L29Rows.Angles
  bands : List Band
  boxes : ∀ i : Fin 35, Local angles bands table i

def project (r : JointRecord) : Record where
  table := r.table
  tablePass := r.tablePass
  data := fun i => {
    base := (r.boxes i).base
    support := by
      intro a ha
      obtain ⟨k,rfl⟩ := List.mem_iff_get.mp ha
      exact L29Rows.to_exact ((r.boxes i).specs k)
    localBox := (r.boxes i).localBox
    trees := (r.boxes i).trees
    controls := (r.boxes i).controls
    residual := fun q => residual ((r.boxes i).payload q)
  }

theorem dual_of_joint (r : JointRecord) : L29Shape.DualStatement :=
  L29Shape.from_record (project r)
theorem shape_of_joint (r : JointRecord) {α j : ℝ}
    (ha : 1 < α) (hu : α ≤ 2) (hj : 1 ≤ j) (hj' : j < 3*(α-1)/2)
    (hk : Real.sqrt (3/2)-1/2 ≤ (3-α)/(2*(α-j))) (hk' : (3-α)/(2*(α-j)) < 1) :
    L29Shape.ShapeStatement α j :=
  L29Shape.certificate_shape (dual_of_joint r) ha hu hj hj' hk hk'
#print axioms dual_of_joint
#print axioms shape_of_joint
end L29Dual
