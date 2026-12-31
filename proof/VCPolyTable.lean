import VCPolyJump
noncomputable section
namespace Old104Bernstein
open Joint104.Bernstein CertBoxes
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

abbrev Coeff := ℕ → ℚ

structure PairRep (p : Poly) (t : Coeff × Coeff) : Prop where
  base : Staged p t.1
  deriv : ∀ q, D p = some q → Staged q t.2

theorem pair18 {p : Poly} {a : Coeff} (hp : Rep p 18 a) :
    PairRep p (Initial9.base a, Initial9.first a) :=
  ⟨⟨18,a,Or.inl rfl,hp,rfl⟩, fun _ h =>
    ⟨19,_,Or.inr (Or.inl rfl),derivative_rep hp (by decide) h,rfl⟩⟩

theorem pair19 {p : Poly} {a : Coeff} (hp : Rep p 19 (Initial9.liftQ 18 a 0 (-1))) :
    PairRep p (Initial9.first a, Initial9.second a) :=
  ⟨⟨19,_,Or.inr (Or.inl rfl),hp,rfl⟩, fun _ h =>
    ⟨20,_,Or.inr (Or.inr rfl),derivative_rep hp (by decide) h,rfl⟩⟩

theorem stage20 {p : Poly} {a : Coeff} (hp : Rep p 20 a) :
    Staged p a := ⟨20,a,Or.inr (Or.inr rfl),hp,rfl⟩

theorem rows_map {α β : Type} {f : Poly → Option Poly} {g : α → β}
    {R : Poly → α → Prop} {S : Poly → β → Prop} {ps qs : List Poly} {xs : List α}
    (rep : List.Forall₂ R ps xs) (h : ps.mapM f = some qs)
    (step : ∀ p a q, R p a → f p = some q → S q (g a)) :
    List.Forall₂ S qs (xs.map g) := by
  have hm := List.mapM_eq_some_iff_forall₂.mp h
  clear h
  induction rep generalizing qs with
  | nil => cases hm; exact .nil
  | cons he _ ih =>
    cases hm with
    | cons hq hs => exact .cons (step _ _ _ he hq) (ih hs)

theorem rows_append {α : Type} {R : Poly → α → Prop} {ps qs : List Poly} {xs ys : List α}
    (h : List.Forall₂ R ps xs) (h' : List.Forall₂ R qs ys) :
    List.Forall₂ R (ps ++ qs) (xs ++ ys) := by
  induction h with
  | nil => exact h'
  | cons he _ ih => exact .cons he ih

theorem paired {ps qs : List Poly} {xs : List (Coeff × Coeff)}
    (rep : List.Forall₂ PairRep ps xs) (h : ps.mapM D = some qs) :
    List.Forall₂ Staged (ps ++ qs) (xs.map Prod.fst ++ xs.map Prod.snd) := by
  refine rows_append ?_ (rows_map rep h (fun _ _ _ he hq => he.deriv _ hq))
  clear h
  induction rep with
  | nil => exact .nil
  | cons he _ ih => exact .cons he.base ih

theorem finish {ps qs : List Poly} {xs : List Coeff}
    (rep : List.Forall₂ Staged ps xs) (h : ps.mapM degree19 = some qs) :
    List.Forall₂ (fun p a => Rep p 20 a) qs xs := by
  simpa only [List.map_id] using
    (rows_map (g := id) (S := fun p a => Rep p 20 a) rep h
      (fun _ _ _ he hq => he.degree_ok hq))

def pairs (b : Box) : List (Coeff × Coeff) :=
  [(Initial9.A19 b 0,Initial9.DA19 b 0),
   (Initial9.A19 b 1,Initial9.DA19 b 1),
   (Initial9.A19 b 2,Initial9.DA19 b 2),
   (Initial9.A19 b 3,Initial9.DA19 b 3),
   (Initial9.A19 b 4,Initial9.DA19 b 4),
   (Initial9.A19 b 5,Initial9.DA19 b 5),
   (Initial9.A19 b 6,Initial9.DA19 b 6),
   (Initial9.A19 b 7,Initial9.DA19 b 7),
   (Initial9.A19 b 8,Initial9.DA19 b 8)]

def prior (b : Box) : List Coeff :=
  [Initial9.before b 0,
   Initial9.before b 1,
   Initial9.before b 2,
   Initial9.before b 3,
   Initial9.before b 4,
   Initial9.before b 5,
   Initial9.before b 6,
   Initial9.before b 7]

def table (b : Box) := (pairs b).map Prod.fst ++ (pairs b).map Prod.snd ++
  (prior b).map (quotQ 19)

theorem table_length (b : Box) : (table b).length = 26 := rfl

theorem table_A19 (b : Box) (k : Fin 9) : (table b)[k.val]? = some (Initial9.A19 b k) := by
  fin_cases k <;> rfl

theorem table_DA19 (b : Box) (k : Fin 9) :
    (table b)[k.val+9]? = some (Initial9.DA19 b k) := by
  fin_cases k <;> rfl

theorem table_J19 (b : Box) (k : Fin 8) :
    (table b)[k.val+18]? = some (Initial9.jq b k) := by
  fin_cases k <;> rfl

theorem rows_at {ps : List Poly} {as' : List Coeff}
    (rep : List.Forall₂ (fun p a => Rep p 20 a) ps as')
    {i : ℕ} {a : Coeff} (h : as'[i]? = some a) :
    Rep (ps[i]?.getD []) 20 a := by
  induction rep generalizing i with
  | nil => simp at h
  | cons he _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst a
      exact he
    | succ i => exact ih (by simpa using h)

end Old104Bernstein
