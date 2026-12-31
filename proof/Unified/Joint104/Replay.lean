import Unified.Joint104.Extras
import Unified.Joint104.Lanes

namespace Joint104.Dual
open Theory01.Usage Literal.Lanes

inductive Instr where
  | leaf (box panel ordinal : Nat)
  | token (tag arg : Nat)
  | row (drop : Bool) (cost : Nat)

def group (tag : Nat) (rs : List Nat) : List Instr :=
  .token tag 0 :: .token 6 rs.length ::
    rs.map (Instr.row (Literal.dropFive rs))

def program : Plan → List Instr
  | .maximum rs => group 3 rs
  | .chord rs => group 4 rs
  | .split l r => .token 2 0 :: (program l ++ program r)

def script (ls : List Leaf) :=
  ls.flatMap fun l => .leaf l.box l.panel l.ordinal :: program l.plan

/-- The key on each event counts preceding parameter leaves in its own panel. -/
structure Visit where
  panel : Nat
  ordinal : Nat
  event : Action

def mark (p : Nat) : Nat → PanelData → List Visit
  | _, [] => []
  | o, a::as' => ⟨p,o,a⟩ :: mark p (if a.tag = 0 then o+1 else o) as'

def visits (d : Data) :=
  d.panels.zipIdx.flatMap fun q => mark q.2 0 q.1

def terms (idx : Index) (n : Nat) (z : Extra) :
    List Pair → Option (List Wide.Term)
  | [] => some []
  | p::ps => do
    let w ← if p.1 < n then idx.get p.1 else z.codes[p.1-n]?
    let ws ← terms idx n z ps
    return (w,p.2)::ws

def interval (i : Nat) (z : Extra) : Literal.Interval :=
  ⟨i,z.a,z.b,z.c,z.d,z.codes.length⟩

def delta (drop : Bool) (r : Nat) (ws : List Wide.Term) (i : Nat) : Int :=
  2^43 * Literal.expand drop r i - Wide.component ws i

def dual (idx : Index) (n : Nat) (drop : Bool) (r : Nat) (a : Action) : Bool :=
  match extras[a.arg]? with
  | none => false
  | some z =>
    match terms idx n z a.pairs with
    | none => false
    | some ws =>
      decide (Wide.weight ws < 2^64) &&
      decide (Literal.Affine (interval a.arg z) (delta drop r ws))

abbrev Active := Option (Bool × Nat)

def advance (idx : Index) (b n : Nat) (v : Visit) (code : List Instr) (active : Active) :
    Option (List Instr × Active) :=
  let a := v.event
  if a.tag = 1 then some (code,none)
  else if a.tag = 8 then do
    let (drop,r) ← active
    if dual idx n drop r a then some (code,active) else none
  else
    match code with
    | [] => none
    | .leaf box panel ordinal :: tail =>
      if a.tag = 0 ∧ b = box ∧ v.panel = panel ∧ v.ordinal = ordinal then
        some (tail,none) else none
    | .token tag arg :: tail =>
      if a.tag ≠ 7 ∧ a.tag = tag ∧ a.arg = arg then some (tail,none) else none
    | .row drop r :: tail =>
      if a.tag = 7 ∧ Literal.signs r = true then some (tail,some (drop,r)) else none

def scan (idx : Index) (b n : Nat) : List Instr → Active → List Visit → Bool
  | code, _, [] => code.isEmpty
  | code, active, v::vs =>
    match advance idx b n v code active with
    | none => false
    | some (rest,next) => scan idx b n rest next vs

def replay (idx : Index) (ls : List Leaf) (d : Data) :=
  scan idx d.box d.base (script ls) none (visits d)

def runBox (idx : Index) (ls : List Leaf) (xs : List Nat) :=
  match readBox xs with
  | some (d,[]) => replay idx ls d
  | _ => false

inductive Trace (idx : Index) (b n : Nat) : List Instr → Active → List Visit → Prop where
  | done {active} : Trace idx b n [] active []
  | step {code active v vs rest next} :
      advance idx b n v code active = some (rest,next) →
      Trace idx b n rest next vs → Trace idx b n code active (v::vs)

theorem trace {idx b n code active vs} (h : scan idx b n code active vs = true) :
    Trace idx b n code active vs := by
  induction vs generalizing code active with
  | nil =>
    cases code with
    | nil => exact .done
    | cons => contradiction
  | cons v vs ih =>
    rw [scan] at h
    cases e : advance idx b n v code active with
    | none => rw [e] at h; contradiction
    | some p =>
      obtain ⟨rest,next⟩ := p
      rw [e] at h
      exact .step e (ih h)

theorem signs {idx b n} {v : Visit} {code active rest next} (tag : v.event.tag = 7)
    (h : advance idx b n v code active = some (rest,next)) :
    ∃ drop r, code = .row drop r :: rest ∧ next = some (drop,r) ∧
      ∀ i ∈ [2,3,13,14], Literal.component r i < 0 := by
  match code with
  | [] | .leaf _ _ _ :: _ | .token _ _ :: _ => simp [advance,tag] at h
  | .row drop r :: tail =>
    simp [advance,tag,Literal.signs] at h
    exact ⟨drop,r,by rw [h.2.1],h.2.2.symm,by simpa using h.1⟩

#print axioms trace
#print axioms signs
end Joint104.Dual
