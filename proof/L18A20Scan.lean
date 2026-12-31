import L18A20Visits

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


/- Part 4b. Reduction of a tag 7 cut in the actual run to a Marker. The
   induction reads all consecutive 8s, including the terminating ray.
   No guessed bound on the number of intervals is necessary. -/
theorem nextState {idx : Dual.Index} {d : Data} {vs : List Dual.Visit}
    {i : ℕ} {w : Dual.Visit} {script code rest : List Dual.Instr}
    {state active next : Dual.Active} (atW : vs[i]? = some w)
    (prev : Dual.before idx d (vs.take i) script state = some (code,active))
    (act : Dual.advance idx d.box d.base w code active = some (rest,next)) :
    Dual.before idx d (vs.take (i+1)) script state = some (rest,next) := by
  induction i generalizing vs script state with
  | zero =>
    cases vs with
    | nil => simp at atW
    | cons x xs =>
      simp at atW
      subst x
      simp [Dual.before] at prev
      rcases prev with ⟨rfl,rfl⟩
      simp [Dual.before,act]
  | succ i ih =>
    cases vs with
    | nil => simp at atW
    | cons x xs =>
      cases ev : Dual.advance idx d.box d.base x script state with
      | none => simp [Dual.before,ev] at prev
      | some y =>
        obtain ⟨newCode,newActive⟩ := y
        simp [Dual.before,ev] at prev
        simpa [Dual.before,ev] using
          (ih (vs := xs) (script := newCode) (state := newActive)
            (by simpa using atW) prev)

theorem keepAtEight (a : Evidence) {d : Data} (hd : d ∈ payload.data)
    {p : ℕ} {w : Dual.Visit} {code : List Dual.Instr} {active : Dual.Active}
    (atW : (Dual.visits d)[p]? = some w) (tag : w.event.tag = 8)
    (start : stateAt d p = some (code,active)) :
    stateAt d (p+1) = some (code,active) := by
  obtain ⟨pr,st,rest,next,before,_,act,ob⟩ :=
    Dual.locate (a.streams d hd).coverage (by simp [Dual.Safe]) atW
  obtain ⟨_,_,_,_,nextEq,restEq,_,_,_⟩ := ob.2 tag
  rw [nextEq,restEq] at act
  exact (nextState atW before act).trans (before.symm.trans start)

theorem headDrop {α : Type} {xs tail : List α} {p : ℕ} {x : α}
    (h : xs.drop p = x::tail) : xs[p]? = some x ∧ xs.drop (p+1) = tail := by
  induction p generalizing xs with
  | zero =>
    simp at h
    subst xs
    exact ⟨rfl,rfl⟩
  | succ p ih =>
    cases xs with
    | nil => simp at h
    | cons y ys => simpa using ih (xs := ys) (by simpa using h)

noncomputable abbrev directory19 := payload.bands.map projectEnds

theorem trailOfRun (a : Evidence) {d : Data} (hd : d ∈ payload.data)
    {panel ordinal z : ℕ} {drop : Bool} {p u v : ℕ} {tail : List Need}
    {es : PanelData} {rest : List Dual.Visit} {code : List Dual.Instr}
    (run : Runs directory19 (.dual u v :: tail) es)
    (window : (Dual.visits d).drop p = Dual.mark panel (ordinal+1) es ++ rest)
    (start : stateAt d p = some (code,some (drop,z))) :
    Trail a d panel ordinal z drop p u v := by
  induction es generalizing p u v with
  | nil => cases run
  | cons x xs ih =>
    cases run with
    | @event _ pending _ _ trans next =>
      have tag : x.tag = 8 := by
        by_contra hn
        simp [Joint104.step,hn] at trans
      rw [Dual.mark,if_neg (by omega : x.tag ≠ 0),List.cons_append] at window
      obtain ⟨loc,later⟩ := headDrop window
      have advance := keepAtEight (a := a) hd loc tag start
      cases hit : payload.bands[x.arg]? with
      | none =>
        simp [Joint104.step, tag, directory19, List.getElem?_map, hit] at trans
      | some m =>
        have harg := (List.getElem?_eq_some_iff.mp hit).choose
        rw [a.dimensions.1] at harg
        let k : Fin 67 := ⟨x.arg,harg⟩
        have mk : rawBand a k = m := Option.some.inj ((raw_at a k).symm.trans hit)
        have join : 0 < v ∧ 0 < m.b ∧ u*m.b = m.a*v := by
          by_contra fail
          simp [Joint104.step, tag, directory19, List.getElem?_map, hit,
            projectEnds, fail] at trans
        refine .step _ code k loc rfl rfl tag rfl start join.1 ?_ ?_
        · rw [mk]; exact join.2.2
        rw [mk]
        have valid := a.decoded.bands m (List.mem_of_getElem? hit)
        rcases valid.1.2.1 with ⟨right,last⟩ | ⟨right,ordered⟩
        · rw [last,right]
          exact .stop _
        · have toNext : Need.dual m.c m.d :: tail = pending := by
            simpa [Joint104.step, tag, directory19, List.getElem?_map, hit,
              projectEnds, join.1, join.2.1, join.2.2, right.ne', ordered] using trans
          subst pending
          exact ih next later advance

/-- A purely syntactic cut, requested at a specific row ordinal. The global
    suffix and local run must meet at this very marker, in the original panel. -/
def CutAt (d : Data) (panel ordinal seq : ℕ) (drop : Bool) (z : ℕ) : Prop :=
  ∃ (p n : ℕ) (x : Action) (xs : PanelData) (suffix : List Dual.Visit)
    (tail : List Need) (code : List Dual.Instr) (active : Dual.Active),
    (Dual.visits d).drop p = Dual.mark panel (ordinal+1) (x::xs) ++ suffix ∧
    Runs directory19 (.markers n :: tail) (x::xs) ∧
    rowNumber d panel ordinal p = seq ∧
    stateAt d p = some (.row drop z :: code,active)

theorem markerOfCut (a : Evidence) {d : Data} (hd : d ∈ payload.data)
    {panel ordinal seq z : ℕ} {drop : Bool} {R : L29Dual.IRow}
    (c : sameCost z R) (cut : CutAt d panel ordinal seq drop z) :
    Marker a d panel ordinal seq drop z R := by
  obtain ⟨p,n,x,xs,suffix,tail,code,st,win,run,no,reach⟩ := cut
  cases run with
  | @event _ pending _ _ trans next =>
    have gate : x.tag = 7 ∧ 0 < n := by
      by_contra hn
      simp [Joint104.step,hn] at trans
    have toNext : Need.dual 0 1 ::
        (if n = 1 then tail else .markers (n-1) :: tail) = pending := by
      simpa [Joint104.step,gate] using trans
    subst pending
    rw [Dual.mark,if_neg (by omega : x.tag ≠ 0),List.cons_append] at win
    obtain ⟨loc,later⟩ := headDrop win
    obtain ⟨pr,active,rest,y,before,_,act,ob⟩ :=
      Dual.locate (a.streams d hd).coverage (by simp [Dual.Safe]) loc
    obtain ⟨d',z',hp,hy,_⟩ := ob.1 gate.1
    have eq := Option.some.inj (before.symm.trans reach)
    have roweq := List.cons.inj (hp.symm.trans (congrArg Prod.fst eq))
    have hdz := Dual.Instr.row.inj roweq.1
    have go : stateAt d (p+1) = some (code,some (drop,z)) := by
      have h := nextState loc before act
      rw [hy,hdz.1,hdz.2,roweq.2] at h
      exact h
    exact ⟨c,p,_,code,st,loc,rfl,rfl,gate.1,no,reach,trailOfRun a hd next later go⟩

#print axioms nextState
#print axioms keepAtEight
#print axioms headDrop
#print axioms trailOfRun
#print axioms markerOfCut
end L18Link19
end
