import Unified.Theory01.Closure

namespace Theory01.Panel49
open Sample

/-- The matrix lookup is independent of the dual event that requested it. -/
def Located (d : Inputs) (m : Fin 67) (b : Band) :=
  d.band m = some b ∧ b.id = m ∧ b.ok = true

def Resolved (d : Inputs) (g : Archive d.jobs) : Node → Prop
  | .event e => rootCheck d e = true
  | .band m => ∃ b, Located d m b
  | .extra m k => ∃ b, Located d m b ∧
      ∃ p, b.extra[k]? = some p ∧ decodeRow p.1 = some p.2
  | .base j => ∃ s ∈ d.rows, s.index = j ∧ Stored g s
  | .angle k => ∃ e ∈ d.angles, e.key = k ∧ Linked g e
  | .family f => ∃ e ∈ d.angles, e.key.2 = f ∧
      ∃ h, g (.family f) h = e.shared

theorem located {d : Inputs} {m : Fin 67} {b : Band}
    (bandsOK : d.bands.all Band.ok = true) (h : d.band m = some b) : Located d m b := by
  unfold Inputs.band at h
  have id := List.find?_some h
  exact ⟨h,of_decide_eq_true id,
    List.all_eq_true.mp bandsOK b (List.mem_of_find?_eq_some h)⟩

theorem linkAngle {d : Inputs} {g : Archive d.jobs} (hg : Honors g)
    {e : Entry} (he : e ∈ d.angles) : Linked g e :=
  hg.link (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨e,he,rfl⟩)))

theorem resolve {d : Inputs} {g : Archive d.jobs} (hg : Honors g)
    (rowsOK : d.rows.all rowCheck = true) (bandsOK : d.bands.all Band.ok = true)
    {v : Node} (h : Live d v) : Resolved d g v := by
  cases v with
  | event => exact h
  | band m =>
    change (d.band m).isSome = true at h
    cases e : d.band m with
    | none => simp [e] at h
    | some b => exact ⟨b,located bandsOK e⟩
  | extra m k =>
    change present d (.extra m k) = true at h
    cases e : d.band m with
    | none => simp [present,e] at h
    | some b =>
      have ht : k < b.extra.length := by simpa [present,e] using h
      have l := located bandsOK e
      have ok := l.2.2
      simp only [Band.ok,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
      exact ⟨b,l,b.extra[k],List.getElem?_eq_getElem ht,ok.2 _ (List.getElem_mem ht)⟩
  | base j =>
    change d.rows.any (fun r => decide (r.index = j)) = true at h
    obtain ⟨s,hs,hj⟩ := List.any_eq_true.mp h
    exact ⟨s,hs,of_decide_eq_true hj,stored hg rowsOK hs⟩
  | angle k =>
    change d.angles.any (fun e => decide (e.key = k)) = true at h
    obtain ⟨e,he,hk⟩ := List.any_eq_true.mp h
    exact ⟨e,he,of_decide_eq_true hk,linkAngle hg he⟩
  | family f =>
    change d.angles.any (fun e => decide (e.key.2 = f)) = true at h
    obtain ⟨e,he,hf⟩ := List.any_eq_true.mp h
    have eq := of_decide_eq_true hf
    subst f
    exact ⟨e,he,rfl,(linkAngle hg he).2.1⟩

/-- A valid event can be entered at any of its absolute pair positions.
The same conclusion holds after any number of dependency edges. -/
def Complete (d : Inputs) (g : Archive d.jobs) :=
  ∀ (n : Nat) (x : Fragment), events[n]? = some x → ∀ v, Path (Edge d) (.event x.2) v → Resolved d g v

theorem complete {d : Inputs} {g : Archive d.jobs} (hg : Honors g)
    (rowsOK : d.rows.all rowCheck = true) (bandsOK : d.bands.all Band.ok = true)
    (reqOK : d.rows.all (requests d) = true)
    (eventOK : events.all (fun x => rootCheck d x.2) = true) : Complete d g := by
  intro n x hx v p
  have m : x ∈ events := List.mem_iff_getElem?.mpr ⟨n,hx⟩
  exact resolve hg rowsOK bandsOK (closed reqOK (List.all_eq_true.mp eventOK x m) p)

theorem pairReference {d : Inputs} {g : Archive d.jobs} (ok : Complete d g)
    {n : Nat} {s : String} {m : Fin 67} {ps : List Weight}
    (hx : events[n]? = some (s,.dual m ps)) {i : Nat} {p : Weight}
    (hp : ps[i]? = some p) :
    Resolved d g (.band m) ∧ Resolved d g (target m p.1) ∧ 0 < p.2.val :=
  ⟨ok _ _ hx _ (.step .here (.matrix m ps)),
   ok _ _ hx _ (.step .here (.weight m ps p (List.mem_iff_getElem?.mpr ⟨i,hp⟩))),p.2.property⟩

/-- If two events use the same base index they read the same specification
and coefficients. No comparison of the two incoming edge labels is needed. -/
theorem sameBase {tasks} {g : Archive tasks} {s t : SourceRow}
    (a : Stored g s) (b : Stored g t) (eq : s.index = t.index) :
    s.spec = t.spec ∧ s.values = t.values := by
  have hs := a.2.2.2
  have ht := b.2.2.2
  rw [eq] at hs
  obtain ⟨p,ps,pr,_⟩ := hs
  obtain ⟨q,qs,qr,_⟩ := ht
  have es := Option.some.inj (ps.symm.trans qs)
  exact ⟨es,pr.symm.trans qr⟩

#print axioms resolve
#print axioms complete
#print axioms pairReference
#print axioms sameBase
end Theory01.Panel49
