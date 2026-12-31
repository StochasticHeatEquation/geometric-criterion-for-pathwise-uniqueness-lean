import Unified.Joint104.Replay
import Unified.Joint104.Matching

namespace Joint104.Dual
open Theory01 Theory01.Usage

/-- All positive weights act on the actual columns at the event's own
addresses. There is no deduplication step that could lose a multiplier. -/
noncomputable def actual (d : Data) (m : Band) (i : Fin 19) : List Pair → Int
  | [] => 0
  | p::ps =>
    let v := (combined d m p.1).getD (Vector.replicate 19 0)
    (p.2 : Int) * v[i] + actual d m i ps

def Correct (idx : Index) (d : Data) (m : Band) (z : Extra) (p : Pair) : Prop :=
  ∃ w v, (if p.1 < d.base then idx.get p.1 else z.codes[p.1-d.base]?) = some w ∧
    combined d m p.1 = some v ∧ Represents w v

theorem terms_sound {idx d m z ps ws} (ok : ∀ p ∈ ps, Correct idx d m z p)
    (e : terms idx d.base z ps = some ws) :
    (∀ w ∈ ws, Wide.Fits w.1) ∧
    ∀ i : Fin 19, Wide.weighted i.val ws = actual d m i ps := by
  induction ps generalizing ws with
  | nil => simp [terms] at e; subst ws; simp [Wide.weighted,actual]
  | cons p ps ih =>
    obtain ⟨w,v,h,t,r⟩ := ok p (by simp)
    cases tail : terms idx d.base z ps with
    | none => simp [terms,tail] at e
    | some rest =>
      have eq : (w,p.2)::rest = ws := by
        by_cases small : p.1 < d.base <;> simp [small] at h <;> simpa [terms,small,h,tail] using e
      subst ws
      obtain ⟨fits,y⟩ := ih (fun _ h' => ok _ (List.mem_cons_of_mem _ h')) tail
      constructor
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact r.1
        · exact fits x hx
      · intro i
        simp only [Wide.weighted,actual,t,Option.getD_some,r.2 i,y i]

theorem correct {base} (matches' : Checks base Framing.specs Framing.rows)
    {d} (hd : d ∈ payload.data) {es} (he : es ∈ d.panels)
    {a} (ha : a ∈ es) {z m} (ez : extras[a.arg]? = some z)
    (em : payload.bands[a.arg]? = some m) :
    ∀ p ∈ a.pairs, Correct (base d.box) d m z p := by
  obtain ⟨z',loc,same⟩ := reflected extra_sound em
  have eq := Option.some.inj (ez.symm.trans loc)
  subst z'
  intro p hp
  obtain ⟨_,_,m',v,loc',_,row,ref⟩ := reference hd he ha hp
  have eq' := Option.some.inj (em.symm.trans loc')
  subst m'
  rcases ref with ⟨lt,i,c,s,h⟩ | ⟨large,_,hv,_⟩
  · obtain ⟨w,code,r⟩ := from_hit matches' h
    exact ⟨w,v,by rw [ite_eq_left lt]; exact code,row,r⟩
  · obtain ⟨w,code,r⟩ := same.rows _ _ hv
    exact ⟨w,v,by rw [ite_eq_right (Nat.not_lt.mpr large)]; exact code,row,r⟩

def bandInterval (i : Nat) (m : Band) : Literal.Interval :=
  ⟨i,m.a,m.b,m.c,m.d,m.rows.length⟩

noncomputable def Difference (d : Data) (m : Band) (drop : Bool) (r : Nat) (ps : List Pair) (i : Nat) :=
  2^43 * Literal.expand drop r i -
    if h : i < 19 then actual d m ⟨i,h⟩ ps else 0

theorem affine {base} (matches' : Checks base Framing.specs Framing.rows)
    {d} (hd : d ∈ payload.data) {es} (he : es ∈ d.panels)
    {a} (ha : a ∈ es) {drop r} (ok : dual (base d.box) d.base drop r a = true)
    (lt : a.arg < 67) :
    ∃ m, payload.bands[a.arg]? = some m ∧ m.Valid ∧
      Literal.Affine (bandInterval a.arg m) (Difference d m drop r a.pairs) := by
  obtain ⟨m,em,mv,_⟩ := matrixAt certified a.arg lt
  obtain ⟨z,ez,reflect⟩ := reflected extra_sound em
  refine ⟨m,em,mv,?_⟩
  unfold dual at ok
  cases et : terms (base d.box) d.base z a.pairs with
  | none => simp [ez,et] at ok
  | some ws =>
    simp only [ez,et,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨fits,eq⟩ := terms_sound (correct matches' hd he ha ez em) et
    have col (i : Nat) (h : i < 19) : delta drop r ws i = Difference d m drop r a.pairs i := by
      simp only [delta,Difference,dite_eq_left h,(Wide.safe fits ok.1 i h).2]
      rw [show Wide.weighted i ws = actual d m ⟨i,h⟩ a.pairs from eq ⟨i,h⟩]
    have intervalOK := ok.2
    obtain ⟨a',b',c',d'⟩ := reflect.bounds
    simp only [Literal.Affine,interval,a',b',c',d',List.map_cons,List.map_nil] at intervalOK
    simp only [Literal.Affine,bandInterval,List.map_cons,List.map_nil]
    simp only [col 0 (by decide),col 1 (by decide),col 2 (by decide),
      col 3 (by decide),col 4 (by decide),col 5 (by decide),col 6 (by decide),
      col 7 (by decide),col 8 (by decide),col 9 (by decide),col 10 (by decide),
      col 11 (by decide),col 12 (by decide),col 13 (by decide),col 14 (by decide),
      col 15 (by decide),col 16 (by decide),col 17 (by decide),col 18 (by decide)] at intervalOK
    exact intervalOK

#print axioms affine
end Joint104.Dual
