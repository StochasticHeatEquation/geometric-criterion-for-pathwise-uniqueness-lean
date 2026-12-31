import Record11
import L18A20Visits
import LiteralJoint18
import Unified.Joint104.ScalarPanel

noncomputable section
namespace L18Link19
open Joint104
open Theory01.Usage Theory01.Framing
open Unified.Local19
open Unified.Theory07.Grid.Fixed Unified.Theory07.Grid
open CertBoxes CertPaper CertOrdered CertAmp
open Unified.Theory06
open CertTree CertConversion CertLiteral SHEUnified.R1
open MeasureTheory SHEUnified.Group24
open Unified.Theory07 (Density)
open Joint104.Literal.Lanes (Plan Leaf atLayer)
open L29Dual (P Valid)
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024


/- Part 5. Match the concrete instruction order, preserving each row occurrence.
   The grammar has no .full leaf. Maxima can occur at the root of a leaf only. -/
open Joint104.Literal.Lanes (Plan Leaf atLayer)

def lineCount : Plan → ℕ
  | .maximum _ => 1
  | .chord _ => 8
  | .split l r => lineCount l + lineCount r

def emit19 : Plan → Tensor → List Token
  | .maximum _, T => .maximum :: terminal [greatest T]
  | .chord _, T => .chord :: terminal (lines 1 (lifted T))
  | .split l r, T => .split :: (emit19 l (halfLo T) ++ emit19 r (halfHi T))

def Eight (a : Evidence) (d : Data) (p o s : ℕ) (ws : List ℕ) (T : Tensor) : Prop :=
  ws.length = 8 ∧ ∀ k ≤ 1, ∀ i ≤ 1, ∀ j ≤ 1,
    Marker a d p o (s + (4*k + 2*i + j)) (Literal.dropFive ws)
      (atLayer ws (4*k+2*i+j)) (T k i j)

theorem makeGroup {a : Evidence} {d : Data} (hd : d ∈ payload.data)
    {p o s : ℕ} {ws : List ℕ} {T : Tensor} (h : Eight a d p o s ws T) :
    Nonempty (L29Dual.GroupData (bands19 a) (base d) 1 T) := by
  obtain ⟨len,matchAt⟩ := h
  refine ⟨⟨Literal.dropFive ws,?_,fun k i j => Classical.choice
    (makeLine hd (matchAt k.val (by omega) i.val (by omega) j.val (by omega)))⟩⟩
  apply groupFlag
  · intro z hz
    obtain ⟨j,hj⟩ := List.getElem?_of_mem hz
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hj
    have t : 4*(j/4) + 2*(j%4/2) + j%2 = j := by omega
    refine ⟨j/4, by omega, j%4/2, by omega, j%2, by omega, ?_⟩
    have m := (matchAt (j/4) (by omega) (j%4/2) (by omega) (j%2) (by omega)).1
    rw [t, atLayer, hj] at m
    exact m
  · intro k hk i hi j hj
    refine ⟨_,?_,(matchAt k hk i hi j hj).1⟩
    have lt : 4*k+2*i+j < ws.length := by omega
    rw [atLayer, List.getElem?_eq_getElem lt, Option.getD_some]
    exact List.getElem_mem _

def SubParse (a : Evidence) (d : Data) (p o : ℕ) : Plan → ℕ → Tensor → Prop
  | .maximum _, _, _ => False
  | .chord ws, s, T => Eight a d p o s ws (lifted T)
  | .split l r, s, T => SubParse a d p o l s (halfLo T) ∧
      SubParse a d p o r (s + lineCount l) (halfHi T)

def RootParse (a : Evidence) (d : Data) (p o : ℕ) (plan : Plan) (T : Tensor) :=
  match plan with
  | .maximum ws => ∃ z, ws = [z] ∧
      Marker a d p o 0 (Literal.dropFive ws) z (greatest T)
  | .chord ws => SubParse a d p o (.chord ws) 0 T
  | .split l r => SubParse a d p o (.split l r) 0 T

theorem makeNodes {a : Evidence} {d : Data} (hd : d ∈ payload.data)
    {p o s : ℕ} {T : Tensor} {u : Plan} (h : SubParse a d p o u s T) :
    Nonempty (L29Dual.Nodes (bands19 a) (base d) T (emit19 u T)) := by
  induction u generalizing s T with
  | maximum ws => exact False.elim h
  | chord ws => exact ⟨.chord (Classical.choice (makeGroup hd h))⟩
  | split l r il ir =>
    rw [SubParse] at h
    exact ⟨.split (Classical.choice (il h.1)) (Classical.choice (ir h.2))⟩

theorem makeEnd {a : Evidence} {d : Data} (hd : d ∈ payload.data)
    {p o : ℕ} {T : Tensor} {u : Plan} (h : RootParse a d p o u T) :
    Nonempty (L29Dual.EndData (bands19 a) (base d) T (emit19 u T)) := by
  cases u with
  | maximum ws =>
    obtain ⟨z,eq,mark⟩ := h
    have bit : Literal.dropFive ws = true ↔ 0 ≤ greatest T 4 := by
      rw [eq]
      simp [Literal.dropFive, mark.1 4 (by decide)]
    exact ⟨.maximum bit (Classical.choice (makeLine hd mark))⟩
  | chord ws =>
    exact ⟨.other (Classical.choice (makeNodes (p := p) (o := o)
      (s := 0) (u := .chord ws) hd h))⟩
  | split l r =>
    exact ⟨.other (Classical.choice (makeNodes (p := p) (o := o)
      (s := 0) (u := .split l r) hd h))⟩

def literalPacket (l : Leaf) : CertStream.Packet := fun k x y c =>
  Literal.Lanes.value (atLayer l.layers k.val) (15 * (2*x.val+y.val) + c.val)

/-- Keep the actual panel, ordinal and plan when transporting to another
    packet. Equality of terminal rows is required only on coordinates 0..14.
    An equality of all packets is NOT necessary for the canonical route. -/
def LeafAt (a : Evidence) (d : Data) (p o : ℕ) (b : Branch Token) :=
  ∃ (l : Leaf) (packet : CertStream.Packet),
    (Dual.leaves d.box)[Control.prefixLength d.box p + o]? = some l ∧
    (l.box,l.panel,l.ordinal) = (d.box,p,o) ∧
    b = .panel packet (emit19 l.plan (CertStream.tensor packet)) ∧
    RootParse a d p o l.plan (CertStream.tensor packet)

def PanelAt (a : Evidence) (d : Data) (q : Panels) (b : Branch Token) :=
  let p := (Record11.panel q).val
  if Parameter.bisectBeta d.box p then
    ∃ l r, b = .split .y l r ∧ LeafAt a d p 0 l ∧ LeafAt a d p 1 r
  else LeafAt a d p 0 b

theorem makeLeaf {a : Evidence} {d : Data} (hd : d ∈ payload.data)
    {p o : ℕ} {b : Branch Token} (h : LeafAt a d p o b) :
    Nonempty (L29Dual.Contents (bands19 a) (base d) b) := by
  obtain ⟨l,packet,loc,_,rfl,parse⟩ := h
  have result := (a.streams d hd).layers l (List.mem_of_getElem? loc)
  exact makeEnd hd parse

theorem makePanel {a : Evidence} {d : Data} (hd : d ∈ payload.data)
    {q : Panels} {b : Branch Token} (h : PanelAt a d q b) :
    Nonempty (L29Dual.Contents (bands19 a) (base d) b) := by
  unfold PanelAt at h
  dsimp only at h
  split at h
  · obtain ⟨l,r,rfl,hl,hr⟩ := h
    exact ⟨(Classical.choice (makeLeaf hd hl), Classical.choice (makeLeaf hd hr))⟩
  · exact makeLeaf hd h

#print axioms makeGroup
#print axioms makeNodes
#print axioms makeEnd
#print axioms makeLeaf
#print axioms makePanel
end L18Link19
end
