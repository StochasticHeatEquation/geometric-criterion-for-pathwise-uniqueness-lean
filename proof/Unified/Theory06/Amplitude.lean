import Unified.Theory06.Subdivision
import Unified.Theory06.Group

noncomputable section
namespace Unified.Theory06

abbrev Tensor := ℕ → ℕ → ℕ → ℕ → ℤ

def row (A : Tensor) (k i j : ℕ) : Row := fun c => A k i j c

def square (x b : ℝ) (p : ℕ → ℕ → Row) :=
  blend x (blend b (p 0 0) (p 0 1)) (blend b (p 1 0) (p 1 1))

def poly (A : Tensor) (t x b : ℝ) : Row :=
  fun c => curve 21 t (fun k => square x b (row A k) c)

def halfLo (A : Tensor) : Tensor := fun k i j c => lower (fun l => A l i j c) k
def halfHi (A : Tensor) : Tensor := fun k i j c => upper 21 (fun l => A l i j c) k

/-- In a full group there are 88 rows, in a chord group eight. -/
def Group (y : Row) (n : ℕ) (A : Tensor) : Prop :=
  ∃ d : Bool, (d = true ↔ ∃ k ≤ n, ∃ i ≤ 1, ∃ j ≤ 1, 0 ≤ A k i j 4) ∧
    ∀ k ≤ n, ∀ i ≤ 1, ∀ j ≤ 1, Tested y d (row A k i j)

inductive Amplitude (y : Row) : Tensor → Prop where
  | full {A} : Group y 21 A → Amplitude y A
  | chord {A B : Tensor} :
      (∀ i ≤ 1, ∀ j ≤ 1, ∀ c < 15, ∀ k ≤ 21, 21*A k i j c ≤
        (21-(k:ℤ))*B 0 i j c + k*B 1 i j c) →
      Group y 1 B → Amplitude y A
  | maximum {A : Tensor} {r : ℕ → ℤ} {d : Bool} :
      (∀ k ≤ 21, ∀ i ≤ 1, ∀ j ≤ 1, ∀ c < 15, A k i j c ≤ r c) →
      (d = true ↔ 0 ≤ r 4) → Tested y d (fun c => r c) → Amplitude y A
  | bisect {A} : Amplitude y (halfLo A) → Amplitude y (halfHi A) → Amplitude y A

theorem cornerGood {A : Tensor} {x b : ℝ} {y : Row} {d : Bool} {k : ℕ}
    (hy : Bounds y) (hx : UnitPt x) (hb : UnitPt b)
    (h : ∀ i ≤ 1, ∀ j ≤ 1, Tested y d (row A k i j)) :
    Good y d (square x b (row A k)) :=
  Good.blend_le hx
    (Good.blend_le hb ((h 0 (by decide) 0 (by decide)).sound hy)
      ((h 0 (by decide) 1 le_rfl).sound hy))
    (Good.blend_le hb ((h 1 le_rfl 0 (by decide)).sound hy)
      ((h 1 le_rfl 1 le_rfl).sound hy))

theorem square_mono {x b : ℝ} (hx : UnitPt x) (hb : UnitPt b)
    {p q : ℕ → ℕ → Row} {c : ℕ} (h : ∀ i ≤ 1, ∀ j ≤ 1, p i j c ≤ q i j c) :
    square x b p c ≤ square x b q c :=
  mix_le hx (mix_le hb (h 0 (by decide) 0 (by decide)) (h 0 (by decide) 1 le_rfl))
    (mix_le hb (h 1 le_rfl 0 (by decide)) (h 1 le_rfl 1 le_rfl))

theorem square_curve (t x b : ℝ) (A : Tensor) :
    poly A t x b = square x b (fun i j c => evalI 21 t (fun k => A k i j c)) := by
  funext c
  unfold poly square blend row evalI mix
  rw [linear, linear, linear]

def Dominated (y z : Row) := ∃ d r, Good y d r ∧ ∀ c < 15, z c ≤ r c

theorem Dominated.mono_le {y z u : Row} (h : Dominated y z)
    (e : ∀ c < 15, u c ≤ z c) : Dominated y u := by
  obtain ⟨d,r,hr,hzr⟩ := h
  exact ⟨d,r,hr,fun c hc => (e c hc).trans (hzr c hc)⟩

theorem halves {t : ℝ} (h : UnitPt t) :
    (∃ u, UnitPt u ∧ t = u/2) ∨ (∃ u, UnitPt u ∧ t = (1+u)/2) := by
  obtain ⟨h0,h1⟩ := h
  by_cases m : t ≤ 1/2
  · exact .inl ⟨2*t, ⟨by linarith, by linarith⟩, by ring⟩
  · exact .inr ⟨2*t-1, ⟨by linarith, by linarith⟩, by ring⟩

theorem Amplitude.sound {y : Row} {A : Tensor} (h : Amplitude y A)
    (hy : Bounds y) {t x b : ℝ} (ht : UnitPt t) (hx : UnitPt x) (hb : UnitPt b) :
    Dominated y (poly A t x b) := by
  induction h generalizing t with
  | @full A group =>
    obtain ⟨d,_,test⟩ := group
    refine ⟨d,poly A t x b,?_,fun _ _ => le_rfl⟩
    exact Good.curve_le (p := fun k => square x b (row A k)) ht
      (fun k hk => cornerGood hy hx hb (test k hk))
  | @chord A B lift group =>
    obtain ⟨d,_,test⟩ := group
    refine ⟨d,_,Good.blend_le ht (cornerGood hy hx hb (test 0 (by decide)))
      (cornerGood hy hx hb (test 1 le_rfl)),?_⟩
    intro c hc
    rw [square_curve]
    have e := square_mono (p := fun i j c => evalI 21 t (fun k => A k i j c))
      (q := fun i j => blend t (row B 0 i j) (row B 1 i j)) (c := c) hx hb
      (fun i hi j hj => chord21 (fun k => A k i j c) _ _ ht (lift i hi j hj c hc))
    exact e.trans_eq (by simp only [square, blend, mix]; ring)
  | @maximum A r d cap _ test =>
    refine ⟨d,_,test.sound hy,?_⟩
    intro c hc
    unfold poly
    refine le_trans (b := curve 21 t (fun _ => (r c : ℝ))) (mono ht ?_) (constant _ _ _).le
    intro k hk
    have e := square_mono (p := row A k) (q := fun _ _ c => (r c : ℝ))
      (c := c) hx hb (fun i hi j hj => Int.cast_le.mpr (cap k hk i hi j hj c hc))
    exact e.trans_eq (by simp only [square, blend, mix]; ring)
  | @bisect A _ _ ihL ihR =>
    rcases halves ht with ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩
    · apply (ihL hu).mono_le
      intro c _
      rw [square_curve, square_curve]
      exact square_mono hx hb fun i _ j _ => lower_bound 21 hu (fun k => A k i j c)
    · apply (ihR hu).mono_le
      intro c _
      rw [square_curve, square_curve]
      exact square_mono hx hb fun i _ j _ => upper_bound 21 hu (fun k => A k i j c)

theorem dual {y p : Row} {A : Tensor} (h : Amplitude y A) (hy : Bounds y)
    {t x b : ℝ} (ht : UnitPt t) (hx : UnitPt x) (hb : UnitPt b)
    (sign : p 4 ≤ 0)
    (controls : ∀ c < 15, 2^38 * p c + (if c = 0 then 1024 else 0) ≤ poly A t x b c) :
    p 13 < 0 ∧ p 14 < 0 ∧ dot (expand false p) y ≤ -(1 / 2^28) := by
  obtain ⟨_,_,hr,le⟩ := h.sound hy ht hx hb
  exact margin hy hr sign (fun c hc => (controls c hc).trans (le c hc))

#print axioms dual
end Unified.Theory06
