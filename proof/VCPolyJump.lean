import VCPolyArithmetic
noncomputable section
namespace Old104Bernstein
open Joint104.Bernstein CertBoxes
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem unbind {α β : Type} {x : Option α} {f : α → Option β} {v : β}
    (h : (x >>= f) = some v) : ∃ a, x = some a ∧ f a = some v :=
  Option.bind_eq_some_iff.mp h

theorem guarded {p : Prop} [Decidable p] {v : Unit} (h : (guard p : Option Unit) = some v) :
    p := by
  by_contra hn
  simp [guard,hn] at h

def quotQ (n : ℕ) (a : ℕ → ℚ) (i : ℕ) : ℚ :=
  ((n:ℚ)-i)/(i+1)*a (i+1)

theorem jump_rep {p q : Poly} {n : ℕ} {a : ℕ → ℚ}
    (hp : Rep p n a) (hn : 0 < n) (h : jump p = some q) :
    a 0 = 0 ∧ Rep q n (quotQ (n-1) a) := by
  unfold jump at h
  obtain ⟨u,hu,h⟩ := unbind h
  have hh := guarded hu
  rw [List.head?_eq_getElem?] at hh
  refine ⟨by simp only [← hp.val,qcoef,Joint104.Bernstein.get,hh,Option.getD_some,
    Int.cast_zero,zero_div],?_⟩
  obtain ⟨t,ht,h⟩ := unbind h
  change some (t ++ [0]) = some q at h
  obtain rfl := Option.some.inj h
  simp only [hp.len] at ht
  have hl := map_length ht
  rw [List.length_range] at hl
  have hq : (t ++ [0]).length = n := by rw [List.length_append,hl]; simp; omega
  refine ⟨hq,?_⟩
  intro i
  by_cases hi : i < n-1
  · have hm := map_at ht (List.getElem?_range hi)
    have hit : i < t.length := by omega
    rw [List.getElem?_eq_getElem hit] at hm
    have eq := exact_div hm
    push_cast [Nat.cast_sub hi.le] at eq
    rw [quotQ,← hp.val,qcoef,qcoef,Joint104.Bernstein.get,
      List.getElem?_append_left hit,List.getElem?_eq_getElem hit,Option.getD_some]
    rw [div_mul_eq_mul_div,← mul_div_assoc,← eq]
    field_simp
  · have hq0 : qcoef (t ++ [0]) i = 0 := by
      by_cases hf : i = t.length
      · simp [qcoef,Joint104.Bernstein.get,hf]
      · exact qzero (by omega)
    rw [hq0,quotQ,hp.zero (by omega : n ≤ i+1),mul_zero]

theorem commute {n : ℕ} {a : ℕ → ℚ} (hn : 0 < n) (h0 : a 0 = 0) :
    Initial9.liftQ n (quotQ (n-1) a) 1 0 =
      quotQ n (Initial9.liftQ n a 1 0) := by
  funext i
  have cast := Nat.cast_sub (R := ℚ) (show 1 ≤ n from hn)
  by_cases hi : i = 0
  · subst i
    simp [Initial9.liftQ,quotQ,cast,h0]
    ring
  · have hi' : 1 ≤ i := by omega
    simp only [Initial9.liftQ,quotQ,cast,Nat.cast_sub hi',Nat.cast_add,Nat.cast_one,
      Nat.sub_add_cancel hi',Nat.add_sub_cancel,sub_add_cancel]
    have h : 0 < (i:ℚ) := by exact_mod_cast hi'
    field_simp [h.ne']
    ring

def to19 (n : ℕ) (a : ℕ → ℚ) :=
  if n = 18 then Initial9.base a else if n = 19 then Initial9.liftQ 19 a 1 0 else a

theorem commute19 {n : ℕ} {a : ℕ → ℚ} (hn : n=18 ∨ n=19 ∨ n=20)
    (h0 : a 0 = 0) : to19 n (quotQ (n-1) a) = quotQ 19 (to19 n a) := by
  rcases hn with rfl|rfl|rfl
  · change Initial9.liftQ 19 (Initial9.liftQ 18 _ 1 0) 1 0 = _
    rw [commute (by decide : 0 < 18) h0]
    exact commute (by decide) (by simp [Initial9.liftQ,h0])
  · exact commute (by decide : 0 < 19) h0
  · rfl

theorem degree_rep {p q : Poly} {n : ℕ} {a : ℕ → ℚ} (hp : Rep p n a)
    (hn : n=18 ∨ n=19 ∨ n=20) (h : degree19 p = some q) :
    Rep q 20 (to19 n a) := by
  unfold degree19 at h
  rw [hp.len] at h
  rcases hn with rfl|rfl|rfl
  · change (elevate p >>= elevate) = some q at h
    obtain ⟨z,hz,hq⟩ := unbind h
    exact elevate_rep (elevate_rep hp (by decide) hz) (by decide) hq
  · exact elevate_rep hp (by decide) h
  · change some p = some q at h
    obtain rfl := Option.some.inj h
    exact hp

def Staged (p : Poly) (a : ℕ → ℚ) : Prop :=
  ∃ n b, (n=18 ∨ n=19 ∨ n=20) ∧ Rep p n b ∧ to19 n b = a

theorem Staged.jump_ok {p q : Poly} {a : ℕ → ℚ} (hp : Staged p a) (h : jump p = some q) :
    Staged q (quotQ 19 a) := by
  obtain ⟨n,b,hn,hb,rfl⟩ := hp
  obtain ⟨h0,hq⟩ := jump_rep hb (by omega) h
  exact ⟨n, quotQ (n-1) b,hn,hq,commute19 hn h0⟩

theorem Staged.degree_ok {p q : Poly} {a : ℕ → ℚ} (hp : Staged p a) (h : degree19 p = some q) :
    Rep q 20 a := by
  obtain ⟨n,b,hn,hb,rfl⟩ := hp
  exact degree_rep hb hn h

end Old104Bernstein
