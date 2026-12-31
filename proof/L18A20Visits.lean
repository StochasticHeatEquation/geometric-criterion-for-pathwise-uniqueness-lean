import L18A20Directory
import L18A20Weights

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


/- Part 4. These propositions record only the parse of the accepted stream.
   No tests on signs, multipliers or affine residuals are assumed here. -/
def stateAt (d : Data) (p : ℕ) :=
  Dual.before (Dual.base d.box) d ((Dual.visits d).take p)
    (Dual.script (Dual.leaves d.box)) none

inductive Trail (a : Evidence) (d : Data) (panel ordinal z : ℕ) (drop : Bool) :
    ℕ → ℕ → ℕ → Prop where
  | stop (p : ℕ) : Trail a d panel ordinal z drop p 0 0
  | step {p u v : ℕ} (visit : Dual.Visit) (code : List Dual.Instr)
      (k : Fin 67)
      (atVisit : (Dual.visits d)[p]? = some visit)
      (atPanel : visit.panel = panel) (atOrdinal : visit.ordinal = ordinal+1)
      (tag : visit.event.tag = 8) (arg : visit.event.arg = k.val)
      (before : stateAt d p = some (code,some (drop,z)))
      (positive : 0 < v) (meet : u * (rawBand a k).b = (rawBand a k).a * v)
      (rest : Trail a d panel ordinal z drop (p+1) (rawBand a k).c (rawBand a k).d) :
      Trail a d panel ordinal z drop p u v

theorem readStep {B : List L29Dual.Band} {d : Data} {drop : Bool} {R : L29Dual.IRow}
    {u v : ℕ} {m : Joint104.Band} {hm : m.Valid}
    (idx : Fin B.length) (fetch : B.get idx = mkBand m hm)
    (ps : L29Dual.Pairs (extRows d m)) (pos : 0 < v)
    (eq : u*m.b = m.a*v)
    (test : Packed.Affine m.a m.b m.c m.d (L29Dual.residualI (L29Dual.drift drop R) ps))
    (tail : ∃ es, L29Dual.Reads B (base d) drop R m.c m.d es) :
    ∃ es, L29Dual.Reads B (base d) drop R u v es := by
  obtain ⟨es,rest⟩ := tail
  suffices h : ∀ b : L29Dual.Band, b = mkBand m hm →
      ∃ pairs : L29Dual.Pairs (base d ++ b.extra),
        b.a*v = u*b.b ∧
        Packed.Affine b.a b.b b.c b.d (L29Dual.residualI (L29Dual.drift drop R) pairs) ∧
        L29Dual.Reads B (base d) drop R b.c b.d es by
    obtain ⟨pairs,join,aff,hs⟩ := h _ fetch
    exact ⟨_,.step ⟨idx,pairs⟩ pos join aff hs⟩
  rintro _ rfl
  exact ⟨ps,eq.symm,test,rest⟩

theorem readTrail {a : Evidence} {d : Data} (hd : d ∈ payload.data)
    {panel ordinal z p u v : ℕ} {drop : Bool} {R : L29Dual.IRow}
    (c : sameCost z R) (h : Trail a d panel ordinal z drop p u v) :
    ∃ es, L29Dual.Reads (bands19 a) (base d) drop R u v es := by
  induction h with
  | stop p => exact ⟨[],.stop⟩
  | @step p u v w code k atVisit _ _ tag arg before pos meet _ ih =>
    have loc : payload.bands[w.event.arg]? = some (rawBand a k) := by
      rw [arg]; exact raw_at a k
    obtain ⟨_,weights,test⟩ :=
      old_step a d hd p w atVisit tag z drop R c code before (rawBand a k) loc
    exact readStep (bandAddr a k) (band_at a k)
      (oldPairs d _ _ weights) pos meet test ih

def rowNumber (d : Data) (panel ordinal p : ℕ) :=
  (((Dual.visits d).take p).filter fun w => w.panel == panel &&
    w.ordinal == ordinal+1 && w.event.tag == 7).length

def Marker (a : Evidence) (d : Data) (panel ordinal seq : ℕ)
    (drop : Bool) (z : ℕ) (R : L29Dual.IRow) : Prop :=
  sameCost z R ∧ ∃ (p : ℕ) (v : Dual.Visit) (rest : List Dual.Instr) (active : Dual.Active),
    (Dual.visits d)[p]? = some v ∧ v.panel = panel ∧ v.ordinal = ordinal+1 ∧
    v.event.tag = 7 ∧ rowNumber d panel ordinal p = seq ∧
    stateAt d p = some (.row drop z :: rest,active) ∧
    Trail a d panel ordinal z drop (p+1) 0 1

theorem makeLine {a : Evidence} {d : Data} (hd : d ∈ payload.data)
    {panel ordinal seq z : ℕ} {drop : Bool} {R : L29Dual.IRow}
    (h : Marker a d panel ordinal seq drop z R) :
    Nonempty (L29Dual.LineData (bands19 a) (base d) drop R) := by
  obtain ⟨c,p,v,rest,st,atVisit,_,_,tag,_,before,trail⟩ := h
  obtain ⟨d',z',rest',st',reach,strict⟩ :=
    (a.streams d hd).markers p v atVisit tag
  change stateAt d p = _ at reach
  rw [before] at reach
  have hz : z = z' := by
    have hh := List.cons.inj (congrArg Prod.fst (Option.some.inj reach))
    exact (Dual.Instr.row.inj hh.1).2
  subst z'
  obtain ⟨es,read⟩ := readTrail hd c trail
  exact ⟨⟨es,old_sign c strict,read⟩⟩

/-- Reconstruct the shared bit from the words of the whole group.
    Agreement is needed on column 4 only. -/
theorem groupFlag {n : ℕ} {T : Tensor} {ws : List ℕ}
    (imgs : ∀ z, z ∈ ws → ∃ k ≤ n, ∃ i ≤ 1, ∃ j ≤ 1, sameCost z (T k i j))
    (covered : ∀ k ≤ n, ∀ i ≤ 1, ∀ j ≤ 1, ∃ z ∈ ws, sameCost z (T k i j)) :
    Literal.dropFive ws = true ↔ ∃ k ≤ n, ∃ i ≤ 1, ∃ j ≤ 1, 0 ≤ T k i j 4 := by
  simp only [Literal.dropFive, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨z,hz,nonneg⟩
    obtain ⟨k,hk,i,hi,j,hj,c⟩ := imgs z hz
    exact ⟨k,hk,i,hi,j,hj,by rw [← c 4 (by decide)]; exact nonneg⟩
  · rintro ⟨k,hk,i,hi,j,hj,nn⟩
    obtain ⟨z,hz,c⟩ := covered k hk i hi j hj
    exact ⟨z,hz,by rw [c 4 (by decide)]; exact nn⟩

#print axioms readStep
#print axioms readTrail
#print axioms makeLine
#print axioms groupFlag
end L18Link19
end
