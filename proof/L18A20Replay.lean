import L18A20Groups
import L18A20Pack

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


/- Direct route. The dictionary words here are actual Dual.matchesAll and
   Dual.extra_sound output. 160-bit guard lanes do not have the 96-bit stride
   of Packed.signed, so explicitly remove the guard bits. -/
open MeasureTheory SHEUnified.Group24
open Unified.Theory07 (Density)
open Unified.Theory07.Grid (actualY)
open CertTree CertConversion CertLiteral SHEUnified.R1
open L29Dual (P Valid)

theorem matchedWord {d : Data} {m : Joint104.Band} {pos : ℕ}
    (loc : payload.bands[pos]? = some m)
    {w : Pair} (hw : Dual.VerifiedWeight d m w) :
    ∃ v z, combined d m w.1 = some v ∧ Dual.Represents z v := by
  obtain ⟨_,v,hit,proof⟩ := hw
  rcases proof with ⟨_,i,c,s,h,_⟩ | ⟨_,_,row,_⟩
  · obtain ⟨z,_,repr⟩ := Dual.from_hit Dual.matchesAll h
    exact ⟨v,z,hit,repr⟩
  · obtain ⟨b,_,reflect⟩ := Dual.reflected Dual.extra_sound loc
    obtain ⟨z,_,repr⟩ := reflect.rows _ _ row
    exact ⟨v,z,hit,repr⟩

def lookedUp (d : Data) (m : Joint104.Band) (w : Pair) :=
  asRow ((combined d m w.1).getD (Vector.replicate 19 0))

theorem compressed {d : Data} {m : Joint104.Band} {pos : ℕ}
    (loc : payload.bands[pos]? = some m)
    {w : Pair} (hw : Dual.VerifiedWeight d m w) :
    ∃ x, (∃ r ∈ base d ++ extra m, V19Row.word96 x r) ∧
      V19Row.word96 x (lookedUp d m w) := by
  obtain ⟨v,z,hit,fit,coeff⟩ := matchedWord loc hw
  have data : V19Row.word96 (compact96 z 19) (asRow v) :=
    signed96 z _ fit coeff
  have read := combined_at d m w.1
  rw [hit,Option.map_some] at read
  exact ⟨_,⟨_,List.mem_of_getElem? read,data⟩,by rw [lookedUp,hit]; exact data⟩

theorem actual_as_sum (d : Data) (m : Joint104.Band) (ps : List Pair) (i : Fin 19) :
    Dual.actual d m i ps = (ps.map fun w => (w.2:ℤ)*lookedUp d m w i).sum := by
  induction ps with
  | nil => rfl
  | cons w ps ih => rw [Dual.actual, List.map_cons, List.sum_cons, ih]; rfl

/-- The existential compression has the exact same 19-coordinate weighted
    sum at this occurrence, for the original base and the actual band. -/
theorem old_event_words {d : Data} {m : Joint104.Band} {pos : ℕ}
    (loc : payload.bands[pos]? = some m) (ps : List Pair)
    (h : ∀ w ∈ ps, Dual.VerifiedWeight d m w) :
    ∃ xs bits, (∀ z ∈ xs, ∃ r ∈ base d ++ extra m, V19Row.word96 z r) ∧
      ∀ i : Fin 19, Packed.total i.val xs bits = Dual.actual d m i ps := by
  obtain ⟨xs,bits,hw,eq⟩ := total_of_sources
    (fun z => ∃ r ∈ base d ++ extra m, V19Row.word96 z r)
    ps (lookedUp d m) (fun w hw => compressed loc (h w hw))
  exact ⟨xs,bits,hw,fun i => (eq i).trans (actual_as_sum d m ps i).symm⟩

variable {n : ℝ → ℝ} {β : ℝ}

theorem packedTrail {a : Evidence} {d : Data} (hd : d ∈ payload.data)
    (valid : Valid n β (base d))
    {p o z start u v : ℕ} {drop : Bool} (h : Trail a d p o z drop start u v) :
    Packed.Stream (R7Support.vec n β) drop z u v := by
  induction h with
  | stop => exact .stop _
  | @step i u v w code k visit _ _ tag arg prev pos meet _ ih =>
    have loc : payload.bands[w.event.arg]? = some (rawBand a k) := by
      rw [arg]; exact raw_at a k
    obtain ⟨_,weights,ok⟩ := old_step a d hd i w visit tag z drop
      (Literal.component z) (fun _ _ => rfl) code prev _ loc
    obtain ⟨xs,bits,src,total⟩ := old_event_words loc _ weights
    let b := mkBand (rawBand a k) (valid_at a k)
    refine .next xs bits pos b.hb meet.symm b.ord ?_ ?_ ih
    · intro x hx
      obtain ⟨r,hr,word⟩ := src x hx
      exact V19Row.packed_source word valid b.valid hr
    · have same : sameCost z (Literal.component z) := fun _ _ => rfl
      rw [residual_eq same] at ok
      refine V19Row.affine_congr ?_ ok
      intro j hj
      rw [Dual.Difference, Packed.diff, dite_eq_left hj, total ⟨j,hj⟩]
      rfl

theorem replayLine {a : Evidence} {d : Data} (hd : d ∈ payload.data)
    (valid : Valid n β (base d))
    {p o seq z : ℕ} {drop : Bool} {R : L29Dual.IRow}
    (h : Marker a d p o seq drop z R) :
    Packed.RowEvidence (R7Support.vec n β) drop R := by
  have neg := (Classical.choice (makeLine hd h)).neg
  refine ⟨z,h.1,?_,?_⟩
  · intro i hi
    have lt : i < 15 := by simp at hi; omega
    change Literal.component z i < 0
    rw [h.1 i lt]
    exact neg i hi
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,t⟩ := h
    exact packedTrail hd valid t

theorem replayGroup {a : Evidence} {d : Data} (hd : d ∈ payload.data)
    (valid : Valid n β (base d))
    {p o s : ℕ} {ws : List ℕ} {T : Tensor} (h : Eight a d p o s ws T) :
    Packed.Evidence (R7Support.vec n β) 1 T := by
  have len := h.1
  apply Exists.intro (Literal.dropFive ws)
  refine ⟨?_,fun k hk i hi j hj => replayLine hd valid (h.2 k hk i hi j hj)⟩
  apply groupFlag
  · intro z hz
    obtain ⟨j,hj⟩ := List.getElem?_of_mem hz
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hj
    have t : 4*(j/4) + 2*(j%4/2) + j%2 = j := by omega
    refine ⟨j/4, by omega, j%4/2, by omega, j%2, by omega, ?_⟩
    have row := (h.2 (j/4) (by omega) (j%4/2) (by omega) (j%2) (by omega)).1
    rw [t,atLayer,hj] at row
    exact row
  · intro k hk i hi j hj
    refine ⟨_,?_,(h.2 k hk i hi j hj).1⟩
    have lt : 4*k+2*i+j < ws.length := by omega
    rw [atLayer,List.getElem?_eq_getElem lt,Option.getD_some]
    exact List.getElem_mem _

theorem replaySub {a : Evidence} {d : Data} (hd : d ∈ payload.data)
    (valid : Valid n β (base d))
    {p o s : ℕ} {T : Tensor} {u : Plan} (h : SubParse a d p o u s T) :
    Packed.Replay (R7Support.vec n β) T := by
  induction u generalizing s T with
  | maximum ws => exact False.elim h
  | chord ws => exact .chord (replayGroup hd valid h)
  | split l r il ir =>
    rw [SubParse] at h
    exact .bisect (il h.1) (ir h.2)

theorem replayRoot {a : Evidence} {d : Data} (hd : d ∈ payload.data)
    (valid : Valid n β (base d))
    {p o : ℕ} {T : Tensor} {u : Plan} (h : RootParse a d p o u T) :
    Packed.Replay (R7Support.vec n β) T := by
  cases u with
  | maximum ws =>
    obtain ⟨z,eq,mark⟩ := h
    refine .maximum (r := greatest T) ?_ ?_ (replayLine hd valid mark)
    · intro k hk i hi j hj c _
      exact Finset.le_sup' (fun t : Idx => T t.1 t.2.1 t.2.2 c)
        (Finset.mem_univ (⟨k,by omega⟩,⟨i,by omega⟩,⟨j,by omega⟩))
    · rw [eq]; simp [Literal.dropFive,mark.1 4 (by decide)]
  | chord ws =>
    exact replaySub (s := 0) (u := .chord ws) (p := p) (o := o) hd valid h
  | split l r =>
    exact replaySub (s := 0) (u := .split l r) (p := p) (o := o) hd valid h

#print axioms matchedWord
#print axioms compressed
#print axioms actual_as_sum
#print axioms old_event_words
#print axioms packedTrail
#print axioms replayLine
#print axioms replayGroup
#print axioms replaySub
#print axioms replayRoot
end L18Link19
end
