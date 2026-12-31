import L18A20Cursor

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

def countAt (prefix0 : List Dual.Visit) (p o : ℕ) :=
  (prefix0.filter fun w => w.panel == p && w.ordinal == o+1 && w.event.tag == 7).length

theorem mark_zero {p P : ℕ} (h : p ≠ P) (es : PanelData) (o r : ℕ) :
    countAt (Dual.mark p o es) P r = 0 := by
  induction es generalizing o with
  | nil => simp [Dual.mark,countAt]
  | cons x xs ih =>
    rw [Dual.mark]
    simpa [countAt,h] using ih (if x.tag = 0 then o+1 else o)

theorem place {es : PanelData} {pending : List Need} {v : Dual.Visit}
    {p o i : ℕ} (run : Runs directory19 pending es)
    (z : o = 0 → ∃ t, pending = .parameter :: t)
    (prior : List Dual.Visit)
    (seen : ∀ r, o = r+1 → prior.foldl see none = some (p,r,countAt prior p r))
    (future : ∀ r, o ≤ r → countAt prior p r = 0)
    (h : (Dual.mark p o es)[i]? = some v) (tag : v.event.tag = 7) :
    ∃ r, v.ordinal = r+1 ∧
      (prior ++ (Dual.mark p o es).take i).foldl see none =
        some (v.panel,r,countAt (prior ++ (Dual.mark p o es).take i) v.panel r) := by
  induction run generalizing i o prior with
  | done => simp [Dual.mark] at h
  | @event pending rest x xs step next ih =>
    have first : o = 0 → x.tag ≠ 0 → x.tag = 1 ∧ ∃ t, rest = .parameter :: t := by
      intro ho hn
      obtain ⟨t,rfl⟩ := z ho
      by_cases ok : x.tag = 1 ∧ (x.arg = 1 ∨ x.arg = 2)
      · simp [Joint104.step,hn,ok] at step
        exact ⟨ok.1,_,step.symm⟩
      · simp [Joint104.step,hn,ok] at step
    cases i with
    | zero =>
      have eq : (⟨p,o,x⟩ : Dual.Visit) = v := Option.some.inj h
      subst v
      change x.tag = 7 at tag
      have pos : 0 < o := by
        by_contra! fail
        have := (first (by omega) (by omega)).1
        omega
      exact ⟨o-1,by dsimp; omega,by simpa using seen (o-1) (by omega)⟩
    | succ i =>
      let u : Dual.Visit := ⟨p,o,x⟩
      let k := if x.tag = 0 then o+1 else o
      let a := prior ++ [u]
      have zero : k = 0 → ∃ t, rest = .parameter :: t := by
        intro eq
        unfold k at eq
        split at eq
        · omega
        · rename_i hn; exact (first eq hn).2
      have active : ∀ r, k = r+1 → a.foldl see none = some (p,r,countAt a p r) := by
        intro r eq
        by_cases hx : x.tag = 0
        · have er : r = o := by simp [k,hx] at eq; exact eq.symm
          subst r
          simp [a, u, see, countAt, hx, show countAt prior p o = 0 from future o le_rfl,
            show (prior.filter (fun w => w.panel == p && w.ordinal == o+1 && w.event.tag == 7)).length = 0 from future o le_rfl]
        · have er : o = r+1 := by simpa [k,hx] using eq
          by_cases ht : x.tag = 7 <;> simp [a, u, see, countAt, hx, seen r er, er, ht, bump]
      have fresh : ∀ r, k ≤ r → countAt a p r = 0 := by
        intro r hr
        have lt : o ≤ r := by unfold k at hr;split at hr <;> omega
        have ne : o ≠ r+1 := by omega
        simpa [countAt, a, u, ne] using future r lt
      have result := ih (i := i) (o := k) zero a active fresh h
      simpa only [Dual.mark,List.take_succ_cons,a,u,k,List.append_assoc,
        List.singleton_append] using result

theorem location {d : Data} (stream : Dual.Stream d)
    {v : Dual.Visit} {i : ℕ} (atV : (Dual.visits d)[i]? = some v) (tag : v.event.tag = 7) :
    ∃ r, v.ordinal = r+1 ∧ ((Dual.visits d).take i).foldl see none =
      some (v.panel,r,rowNumber d v.panel r i) := by
  let flatten (ps : List PanelData) (p : ℕ) :=
    (ps.zipIdx p).flatMap fun q => Dual.mark q.2 0 q.1
  have aux (ps : List PanelData) (p : ℕ) (prior : List Dual.Visit)
      (runs : ∀ es ∈ ps, Runs directory19 [.parameter] es)
      (fresh : ∀ P ≥ p, ∀ r, countAt prior P r = 0) (j : ℕ)
      (atW : (flatten ps p)[j]? = some v) :
      ∃ r, v.ordinal = r+1 ∧
        (prior ++ (flatten ps p).take j).foldl see none =
          some (v.panel,r,countAt (prior ++ (flatten ps p).take j) v.panel r) := by
    induction ps generalizing j p prior with
    | nil => simp [flatten] at atW
    | cons es ps ih =>
      have ef : flatten (es::ps) p = Dual.mark p 0 es ++ flatten ps (p+1) := by
        simp [flatten]
      rw [ef] at atW ⊢
      by_cases small : j < (Dual.mark p 0 es).length
      · rw [List.getElem?_append_left small] at atW
        rw [List.take_append_of_le_length small.le]
        exact place (runs es List.mem_cons_self) (fun _ => ⟨[],rfl⟩) prior
          (fun r hr => by omega) (fun r _ => fresh p le_rfl r) atW tag
      · have ge := Nat.le_of_not_gt small
        rw [List.getElem?_append_right ge] at atW
        rw [List.take_append,List.take_of_length_le ge,← List.append_assoc]
        apply ih (p+1) _ (fun e he => runs _ (List.mem_cons_of_mem _ he)) _ _ atW
        intro P hp r
        have same : countAt (prior ++ Dual.mark p 0 es) P r =
            countAt prior P r + countAt (Dual.mark p 0 es) P r := by simp [countAt]
        rw [same, fresh P (by omega),mark_zero (by omega), Nat.zero_add]
  exact aux d.panels 0 [] stream.trees (by intros;rfl) i atV

theorem recorded_of_script {d : Data} (stream : Dual.Stream d) {drop : Bool} {z p o s : ℕ}
    {pre tail : List Dual.Instr} (ok : Clean pre)
    (code : Dual.script (Dual.leaves d.box) = pre ++ .row drop z :: tail)
    (pos : pre.foldl eat none = some (p,o,s)) :
    Recorded d p o s drop z := by
  obtain ⟨i,v,a,h,tag,before,eq⟩ := seek stream.coverage none pre tail code ok
  obtain ⟨r,e,c⟩ := location stream h tag
  have be := Option.some.inj (c.symm.trans (eq.trans pos))
  rcases Prod.mk.inj be with ⟨rfl,hs⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hs
  exact ⟨i,v,tail,a,h,rfl,e,tag,rfl,before⟩

#print axioms mark_zero
#print axioms place
#print axioms location
#print axioms recorded_of_script
end L18Link19
end
