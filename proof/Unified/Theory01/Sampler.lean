import Unified.Theory01.EventLink

/-!
A job-independent partial source. In e3c7efea, groupAll uses one sampler at
receipt and coordinate, with no witness or worker argument. Here the keys
are record fields. Equality is only inferred at equal keys of one source.
No choice of mesh, recurrence group, or analytic enclosure is certified here.
-/
namespace Theory01

abbrev Source := Field → Option Read

def Served (σ : Source) (jobs : List (List Read)) : Prop :=
  ∀ task ∈ jobs, ∀ r ∈ task, σ r.fact.1 = some r

def accepts (σ : Source) (jobs : List (List Read)) : Bool :=
  jobs.all fun task => task.all fun r => decide (σ r.fact.1 = some r)

theorem accepts_iff (σ : Source) (jobs : List (List Read)) :
    accepts σ jobs = true ↔ Served σ jobs := by
  simp only [accepts,Served,List.all_eq_true,decide_eq_true_eq]

variable {σ : Source} {xs ys : List (List Read)}

theorem Served.append (hx : Served σ xs) (hy : Served σ ys) : Served σ (xs ++ ys) := by
  intro task m
  rcases List.mem_append.mp m with h | h
  · exact hx _ h
  · exact hy _ h

theorem Served.value {x y : Read} (hx : σ x.fact.1 = some x)
    (hy : σ y.fact.1 = some y) (eq : x.fact.1 = y.fact.1) : x = y := by
  rw [eq] at hx
  exact Option.some.inj (hx.symm.trans hy)

/-- There is no separate compatibility test over the product of the shards. -/
theorem Served.archive (s : Served σ xs) : ∃ g : Archive xs, Honors g := by
  apply fromFacts (facts xs)
  intro i j f hf t ht e
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
  exact congrArg Read.fact (Served.value (s _ i.property x hx) (s _ j.property y hy) e)

/-- In particular, a separately established witness need not be reconstructed
inside the extending shard. Even the jobs themselves need not be nested. -/
theorem Served.transport (sx : Served σ xs) (sy : Served σ ys)
    {g : Archive xs} {k : Archive ys} (hg : Honors g) (hk : Honors k)
    (a : Field) (p : unionOf (footprint xs) a) (q : unionOf (footprint ys) a) :
    g a p = k a q := by
  obtain ⟨i,f,hf,ef⟩ := p
  obtain ⟨j,t,ht,et⟩ := q
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
  have e := Served.value (sx _ i.property x hx) (sy _ j.property y hy) (ef.trans et.symm)
  subst y a
  exact (hg i _ (List.mem_map.mpr ⟨_,hx,rfl⟩)).trans
    (hk j _ (List.mem_map.mpr ⟨_,hy,rfl⟩)).symm

/-- A finite source can be implemented by the first matching address. A
later malformed duplicate cannot certify two different payloads. -/
def lookup (rs : List Read) : Source :=
  fun a => rs.find? (fun r => decide (r.fact.1 = a))

/-- Reachability along a finite dependency path. The root need not read a
transitive dependency directly. -/
inductive Path {α : Type} (edge : α → α → Prop) (root : α) : α → Prop where
  | here : Path edge root root
  | step {u v} : Path edge root u → edge u v → Path edge root v

theorem Path.closed {α : Type} {edge : α → α → Prop} {root v : α}
    (p : Path edge root v) {P : α → Prop} (start : P root)
    (next : ∀ a b, P a → edge a b → P b) : P v := by
  induction p with
  | here => exact start
  | step _ h ih => exact next _ _ ih h

#print axioms Served.archive
#print axioms Served.transport
#print axioms Path.closed
end Theory01
