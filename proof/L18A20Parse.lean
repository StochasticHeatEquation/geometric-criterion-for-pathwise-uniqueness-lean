import L18A20Replay
import L18A20Terminal
import L18A20Slice

noncomputable section
namespace L18Link19
open Joint104
open Theory01.Usage Theory01.Framing
open Unified.Local19
open Unified.Theory07.Grid.Fixed Unified.Theory07.Grid
open CertBoxes CertPaper CertOrdered CertAmp
open Unified.Theory06
open CertTree CertConversion CertLiteral SHEUnified.R1
open Joint104.Literal.Lanes (Plan Leaf atLayer)
open L29Dual (P Valid)
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024


/- Primary application. The leaf tensor is definitionally the 104 tensor.
   All remaining stream obligations concern syntax, never estimates. -/
namespace Direct
variable {n : ℝ → ℝ} {β : ℝ}
open Joint104.Literal.Lanes (Detailed Regular divide divide_regular)
open SHEUnified.Group24

def cuts (d : Data) (p o : ℕ) : Plan → ℕ → Prop
  | .maximum _, _ => False
  | .chord ws, s => ∀ k ≤ 1, ∀ i ≤ 1, ∀ j ≤ 1,
      Recorded d p o (s+(4*k+2*i+j)) (Literal.dropFive ws) (atLayer ws (4*k+2*i+j))
  | .split l r, s => cuts d p o l s ∧ cuts d p o r (s + lineCount l)

def rootCuts (d : Data) (p o : ℕ) : Plan → Prop
  | .maximum ws => Recorded d p o 0 (Literal.dropFive ws) (atLayer ws 0)
  | .chord ws => cuts d p o (.chord ws) 0
  | .split l r => cuts d p o (.split l r) 0

theorem parseBelow (a : Evidence) {d : Data} (hd : d ∈ payload.data)
    {p o s : ℕ} {xs : List ℕ} {T : Tensor} {u : Plan}
    (reg : Regular xs 22) (coord : Aligned xs T) (dt : Detailed xs u)
    (read : cuts d p o u s) : SubParse a d p o u s T := by
  induction u generalizing s xs T with
  | maximum ws => exact False.elim read
  | chord ws =>
    refine ⟨dt.1,?_⟩
    intro k hk i hi j hj
    exact markerOfCut a hd (chordCost dt coord k hk i hi j hj) (cutOfRecorded a hd (read k hk i hi j hj))
  | split l r il ir =>
    have next := childData reg coord dt
    have rr := divide_regular reg
    have regR : Regular (divide 22 xs).2.reverse 22 := by
      simpa [Literal.Lanes.Regular] using rr.2
    exact ⟨il rr.1 next.1 dt.2.1 read.1,ir regR next.2 dt.2.2 read.2⟩

theorem parseRoot (a : Evidence) {d : Data} (hd : d ∈ payload.data)
    (l : Leaf) (hl : l ∈ Dual.leaves d.box) {p o : ℕ}
    (read : rootCuts d p o l.plan) :
    RootParse a d p o l.plan (CertStream.tensor (literalPacket l)) := by
  obtain ⟨⟨len,fits,_⟩,dt⟩ := (a.streams d hd).layers l hl
  have reg : Regular l.layers 22 := ⟨len,fits⟩
  have eq := atRoot l
  cases hu : l.plan with
  | maximum ws =>
    rw [hu] at read dt
    have one : ws = [atLayer ws 0] := by
      have e : ws.length = 1 := dt.1
      cases ws with
      | nil => simp at e
      | cons z zs =>
        have e' : zs = [] := by simpa using e
        subst zs
        rfl
    exact ⟨_,one,markerOfCut a hd (maximumCost reg dt eq) (cutOfRecorded a hd read)⟩
  | chord ws =>
    rw [hu] at read dt
    exact parseBelow a hd reg eq dt (s := 0) read
  | split left right =>
    rw [hu] at read dt
    exact parseBelow a hd reg eq dt (s := 0) read

def literalBranch (l : Leaf) : Branch Token :=
  .panel (literalPacket l) (emit19 l.plan (CertStream.tensor (literalPacket l)))

def actualLeaf (d : Data) (p o : ℕ) (b : Branch Token) :=
  ∃ l, (Dual.leaves d.box)[Control.prefixLength d.box p + o]? = some l ∧
    (l.box,l.panel,l.ordinal) = (d.box,p,o) ∧ b = literalBranch l ∧ rootCuts d p o l.plan

def actualPanel (d : Data) (q : Panels) (b : Branch Token) :=
  let p := (Record11.panel q).val
  if Parameter.bisectBeta d.box p then
    ∃ l r, b = .split .y l r ∧ actualLeaf d p 0 l ∧ actualLeaf d p 1 r
  else actualLeaf d p 0 b

theorem actualReplay (a : Evidence) {d : Data} (hd : d ∈ payload.data)
    (valid : Valid n β (base d)) {b : Branch Token} {q : Panels} (h : actualPanel d q b) :
    V19Row.replayTree (R7Support.vec n β) (tree b) := by
  have one {p o : ℕ} {t : Branch Token} (leaf : actualLeaf d p o t) :
      V19Row.replayTree (R7Support.vec n β) (tree t) := by
    obtain ⟨l,loc,_,rfl,read⟩ := leaf
    exact replayRoot hd valid (parseRoot a hd l (List.mem_of_getElem? loc) read)
  unfold actualPanel at h
  dsimp only at h
  split at h
  · obtain ⟨left,right,rfl,l,r⟩ := h
    exact ⟨one l,one r⟩
  · exact one h

#print axioms parseBelow
#print axioms parseRoot
#print axioms actualReplay
end Direct
end L18Link19
end
