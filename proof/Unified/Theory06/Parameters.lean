import Unified.Theory06.Amplitude

noncomputable section
namespace Unified.Theory06

theorem swap (n m : ℕ) (x b : ℝ) (A : ℕ → ℕ → ℝ) :
    curve n x (fun i => curve m b (A i)) =
    curve m b (fun j => curve n x (fun i => A i j)) := by
  simp only [binomial, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

def surface (n m : ℕ) (A : Tensor) (t x b : ℝ) : Row := fun c =>
  curve 21 t (fun k => curve n x (fun i => evalI m b (fun j => A k i j c)))

def cutX (f : (ℕ → ℤ) → ℕ → ℤ) (A : Tensor) : Tensor :=
  fun k i j c => f (fun l => A k l j c) i
def cutB (f : (ℕ → ℤ) → ℕ → ℤ) (A : Tensor) : Tensor :=
  fun k i j c => f (fun l => A k i l c) j

def CornerTest (n m : ℕ) (A B : Tensor) : Prop :=
  ∀ k ≤ 21, ∀ c < 15, ∀ i ≤ n, ∀ j ≤ m,
  (n:ℤ)*m*A k i j c ≤
    ((n:ℤ)-i)*(((m:ℤ)-j)*B k 0 0 c+j*B k 0 1 c) +
    i*(((m:ℤ)-j)*B k 1 0 c+j*B k 1 1 c)

inductive Panels (n m : ℕ) (y : Row) : Tensor → Prop where
  | leaf {A B} : CornerTest n m A B → Amplitude y B → Panels n m y A
  | first {A} : Panels n m y (cutX lower A) → Panels n m y (cutX (upper n) A) →
      Panels n m y A
  | second {A} : Panels n m y (cutB lower A) → Panels n m y (cutB (upper m) A) →
      Panels n m y A

variable {n m : ℕ} {t x b : ℝ} {y : Row} {A B : Tensor}

theorem CornerTest.bound (h : CornerTest n m A B)
    (hn : 0 < n) (hm : 0 < m) (ht : UnitPt t) (hx : UnitPt x) (hb : UnitPt b) :
    ∀ c < 15, surface n m A t x b c ≤ poly B t x b c := by
  intro c hc
  unfold surface poly
  apply mono ht
  intro k hk
  apply rectangle hn hm hx hb (fun i j => (A k i j c : ℝ))
    (B k 0 0 c) (B k 0 1 c) (B k 1 0 c) (B k 1 1 c)
  intro i hi j hj
  exact_mod_cast h k hk c hc i hi j hj

private theorem cut_first (ht : UnitPt t) (hb : UnitPt b) {u : ℝ}
    {f : (ℕ → ℤ) → ℕ → ℤ} (le : ∀ a, evalI n x a ≤ evalI n u (f a)) :
    ∀ c < 15, surface n m A t x b c ≤ surface n m (cutX f A) t u b c := by
  intro c _
  unfold surface
  apply mono ht
  intro k _
  unfold evalI
  rw [swap n m x b (fun i j => (A k i j c : ℝ)),
    swap n m u b (fun i j => (cutX f A k i j c : ℝ))]
  exact mono hb fun j _ => le (fun i => A k i j c)

private theorem cut_second (ht : UnitPt t) (hx : UnitPt x) {u : ℝ}
    {f : (ℕ → ℤ) → ℕ → ℤ} (le : ∀ a, evalI m b a ≤ evalI m u (f a)) :
    ∀ c < 15, surface n m A t x b c ≤ surface n m (cutB f A) t x u c := by
  intro c _
  unfold surface
  exact mono ht fun k _ => mono hx fun i _ => le (fun j => A k i j c)

theorem Panels.sound (h : Panels n m y A) (hy : Bounds y)
    (hn : 0 < n) (hm : 0 < m) (ht : UnitPt t) (hx : UnitPt x) (hb : UnitPt b) :
    Dominated y (surface n m A t x b) := by
  induction h generalizing x b with
  | leaf test amp => exact (amp.sound hy ht hx hb).mono_le (test.bound hn hm ht hx hb)
  | first _ _ ihL ihR =>
    rcases halves hx with ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩
    · exact (ihL hu hb).mono_le (cut_first ht hb (lower_bound n hu))
    · exact (ihR hu hb).mono_le (cut_first ht hb (upper_bound n hu))
  | second _ _ ihL ihR =>
    rcases halves hb with ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩
    · exact (ihL hx hu).mono_le (cut_second ht hx (lower_bound m hu))
    · exact (ihR hx hu).mono_le (cut_second ht hx (upper_bound m hu))

/-- Before any parameter subdivision, in normalized coordinates.
The control error and constant charge are in units 2⁻³⁸. -/
theorem residual {p : Row} (h : Panels n m y A) (hy : Bounds y)
    (hn : 0 < n) (hm : 0 < m) (ht : UnitPt t) (hx : UnitPt x) (hb : UnitPt b)
    (sign : p 4 ≤ 0)
    (controls : ∀ c < 15, 2^38*p c + (if c = 0 then 1024 else 0) ≤ surface n m A t x b c) :
    p 13 < 0 ∧ p 14 < 0 ∧ dot (expand false p) y ≤ -(1 / 2^28) := by
  obtain ⟨_,_,hr,le⟩ := h.sound hy hn hm ht hx hb
  exact margin hy hr sign (fun c hc => (controls c hc).trans (le c hc))

#print axioms residual
end Unified.Theory06
