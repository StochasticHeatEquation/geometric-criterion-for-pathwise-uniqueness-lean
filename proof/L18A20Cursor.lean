import L18A20Slice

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

abbrev Cursor := Option (ℕ × ℕ × ℕ)
def bump (q : Cursor) : Cursor := q.map fun a => (a.1,a.2.1,a.2.2+1)
def see (q : Cursor) (v : Dual.Visit) : Cursor :=
  if v.event.tag = 0 then some (v.panel,v.ordinal,0)
  else if v.event.tag = 7 then bump q else q
def eat (q : Cursor) : Dual.Instr → Cursor
  | .leaf _ p o => some (p,o,0)
  | .row _ _ => bump q
  | .token _ _ => q

def Clean (xs : List Dual.Instr) := ∀ x, Dual.Instr.token 0 x ∉ xs

theorem consume_step {d : Data} {idx : Dual.Index}
    {v : Dual.Visit} {i : Dual.Instr} {tail rest : List Dual.Instr}
    {st y : Dual.Active} (q : Cursor) (a : v.event.tag ≠ 1) (b : v.event.tag ≠ 8)
    (ok : ∀ x, i ≠ Dual.Instr.token 0 x)
    (act : Dual.advance idx d.box d.base v (i::tail) st = some (rest,y)) :
    rest = tail ∧ see q v = eat q i := by
  cases i with
  | leaf g p o =>
    simp only [Dual.advance,a,b,↓reduceIte] at act
    split at act
    · rename_i h
      obtain ⟨t,_,rfl,rfl⟩ := h
      exact ⟨(congrArg Prod.fst (Option.some.inj act)).symm,by simp [see,eat,t]⟩
    · contradiction
  | token t arg =>
    simp only [Dual.advance,a,b,↓reduceIte] at act
    split at act
    · rename_i h
      have neq : v.event.tag ≠ 0 := fun e => ok arg (by rw [← h.2.1,e])
      exact ⟨(congrArg Prod.fst (Option.some.inj act)).symm,by simp [see,eat,neq,h.1]⟩
    · contradiction
  | row drop z =>
    simp only [Dual.advance,a,b,↓reduceIte] at act
    split at act
    · rename_i h
      exact ⟨(congrArg Prod.fst (Option.some.inj act)).symm,by simp [see,eat,h.1]⟩
    · contradiction

theorem seek {idx : Dual.Index} {d : Data}
    {code : List Dual.Instr} {st : Dual.Active} {vs : List Dual.Visit}
    (trace : Dual.VerifiedTrace idx d code st vs)
    (q : Cursor) {drop : Bool} {z : ℕ} (pre tail : List Dual.Instr)
    (eq : code = pre ++ .row drop z :: tail) (ok : Clean pre) :
    ∃ (n : ℕ) (v : Dual.Visit) (a : Dual.Active),
      vs[n]? = some v ∧ v.event.tag = 7 ∧
      Dual.before idx d (vs.take n) code st = some (.row drop z::tail,a) ∧
      (vs.take n).foldl see q = pre.foldl eat q := by
  induction trace generalizing q pre with
  | done => simp at eq
  | @step code st w ws rest y act ob tr ih =>
    by_cases free : w.event.tag = 1 ∨ w.event.tag = 8
    · have er : rest = code := by
        rcases free with t|t
        · simp [Dual.advance,t] at act
          exact act.1.symm
        · exact (ob.2 t).choose_spec.choose_spec.choose_spec.2.2.1
      have e : see q w = q := by rcases free with t|t <;> simp [see,t]
      obtain ⟨n,v,a,get,tag,before,c⟩ := ih q pre (er.trans eq) ok
      exact ⟨n+1,v,a,get,tag,by simp [Dual.before,act,before],by simp [e,c]⟩
    push Not at free
    subst code
    cases pre with
    | nil =>
      have tag : w.event.tag = 7 := by
        by_contra hn
        simp [Dual.advance,free.1,free.2,hn] at act
      exact ⟨0,w,st,rfl,tag,rfl,rfl⟩
    | cons i pre =>
      have clean : Clean pre := fun x h => ok x (List.mem_cons_of_mem _ h)
      have head : ∀ x, i ≠ Dual.Instr.token 0 x := fun x e => ok x (by rw [e];exact List.mem_cons_self)
      rw [List.cons_append] at act
      obtain ⟨er,e⟩ := consume_step (d := d) q free.1 free.2 head act
      obtain ⟨n,v,a,get,tag,before,c⟩ := ih (eat q i) pre er clean
      exact ⟨n+1,v,a,get,tag,by simp [Dual.before,act,before],by simp [e,c]⟩

#print axioms consume_step
#print axioms seek
end L18Link19
end
