import Raw9

/- The paper uses only the last two strict signs. Adapted from the locked
   Theory06.Group and Amplitude proofs, preserving every other operation. -/
noncomputable section
namespace L18Finite
open Unified.Theory06 Finset
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

structure PaperSigns (r : Row) : Prop where
  last : r 13 < 0
  final : r 14 < 0

structure PaperGood (y : Row) (drop : Bool) (r : Row) : Prop extends PaperSigns r where
  dual : dot (expand drop r) y ≤ 0

/-- Data supplied by group signs and the per-row cleared endpoint tests. -/
structure PaperTested (y : Row) (drop : Bool) (r : Row) : Prop extends PaperSigns r where
  chain : Chain (expand drop r) y 0 1

theorem PaperTested.sound {y r : Row} {drop : Bool} (h : PaperTested y drop r) (hy : Bounds y) :
    PaperGood y drop r := ⟨h.toPaperSigns, allTiers hy h.chain⟩

theorem PaperGood.blend_le {y p q : Row} {d : Bool} {t : ℝ} (ht : UnitPt t)
    (hp : PaperGood y d p) (hq : PaperGood y d q) : PaperGood y d (blend t p q) := by
  refine ⟨⟨mix_lt ht hp.last hq.last, mix_lt ht hp.final hq.final⟩, ?_⟩
  have e : expand d (blend t p q) = blend t (expand d p) (expand d q) := by
    funext i
    simp only [expand, blend, mix]
    split_ifs <;> ring
  rw [e, dot_blend]
  simpa [mix] using mix_le ht hp.dual hq.dual

theorem PaperGood.curve_le {y : Row} {d : Bool} {t : ℝ} (ht : UnitPt t)
    {n : ℕ} {p : ℕ → Row} (h : ∀ i ≤ n, PaperGood y d (p i)) :
    PaperGood y d (fun j => curve n t (fun i => p i j)) := by
  induction n generalizing p with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    exact PaperGood.blend_le ht (ih (p := p) fun i hi => h i (by omega))
      (ih (p := fun i => p (i+1)) fun i hi => h (i+1) (by omega))

/-- The sign of the true fifth drift coefficient is used only if the group
dropped it. The proof does not assume any sign of the *other* group entries
at that coordinate. -/
theorem Papermargin {y p r : Row} {d : Bool} (hy : Bounds y) (hr : PaperGood y d r)
    (h5 : p 4 ≤ 0)
    (bound : ∀ j < 15, 2^38 * p j + (if j = 0 then 1024 else 0) ≤ r j) :
    p 13 < 0 ∧ p 14 < 0 ∧ dot (expand false p) y ≤ -(1 / 2^28) := by
  have neg (j : ℕ) (hj : j < 15) (hz : j ≠ 0) (hn : r j < 0) : p j < 0 := by
    have e := bound j hj
    rw [ite_eq_right hz, add_zero] at e
    linarith only [e, hn]
  refine ⟨neg 13 (by decide) (by decide) hr.last,
    neg 14 (by decide) (by decide) hr.final, ?_⟩
  have step (i : ℕ) : 2^38 * expand false p i + (if i = 0 then 1024 else 0) ≤ expand d r i := by
    by_cases z : i = 0
    · subst i
      simpa [expand, slot] using bound 0 (by decide)
    by_cases f : i = 5 ∧ d = true
    · obtain ⟨rfl,rfl⟩ := f
      norm_num [expand, slot]
      linarith only [h5]
    have ne : slot i ≠ 0 := by unfold slot; split_ifs <;> omega
    simp only [expand, ite_eq_right f, ite_eq_right z, Bool.false_eq_true, and_false, ↓reduceIte, add_zero]
    by_cases hs : slot i < 13
    · rw [ite_eq_left hs, ite_eq_left hs]
      simpa [ne] using bound (slot i) (by omega)
    · simp [hs]
  have e : (∑ i ∈ range 19, (2^38 * expand false p i + (if i = 0 then 1024 else 0))*y i) ≤
      dot (expand d r) y :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (step i) (hy.pos i (mem_range.mp hi))
  have z : (∑ i ∈ range 19, (if i = 0 then (1024:ℝ) else 0)*y i) = 1024 := by
    simp [ite_mul, hy.one]
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, z] at e
  change 2^38 * dot (expand false p) y + 1024 ≤ dot (expand d r) y at e
  linarith only [e, hr.dual]

def PaperGroup (y : Row) (n : ℕ) (A : Tensor) : Prop :=
  ∃ d : Bool, (d = true ↔ ∃ k ≤ n, ∃ i ≤ 1, ∃ j ≤ 1, 0 ≤ A k i j 4) ∧
    ∀ k ≤ n, ∀ i ≤ 1, ∀ j ≤ 1, PaperTested y d (row A k i j)

inductive PaperAmplitude (y : Row) : Tensor → Prop where
  | full {A} : PaperGroup y 21 A → PaperAmplitude y A
  | chord {A B : Tensor} :
      (∀ i ≤ 1, ∀ j ≤ 1, ∀ c < 15, ∀ k ≤ 21, 21*A k i j c ≤
        (21-(k:ℤ))*B 0 i j c + k*B 1 i j c) →
      PaperGroup y 1 B → PaperAmplitude y A
  | maximum {A : Tensor} {r : ℕ → ℤ} {d : Bool} :
      (∀ k ≤ 21, ∀ i ≤ 1, ∀ j ≤ 1, ∀ c < 15, A k i j c ≤ r c) →
      (d = true ↔ 0 ≤ r 4) → PaperTested y d (fun c => r c) → PaperAmplitude y A
  | bisect {A} : PaperAmplitude y (halfLo A) → PaperAmplitude y (halfHi A) → PaperAmplitude y A

theorem PapercornerGood {A : Tensor} {x b : ℝ} {y : Row} {d : Bool} {k : ℕ}
    (hy : Bounds y) (hx : UnitPt x) (hb : UnitPt b)
    (h : ∀ i ≤ 1, ∀ j ≤ 1, PaperTested y d (row A k i j)) :
    PaperGood y d (square x b (row A k)) :=
  PaperGood.blend_le hx
    (PaperGood.blend_le hb ((h 0 (by decide) 0 (by decide)).sound hy)
      ((h 0 (by decide) 1 le_rfl).sound hy))
    (PaperGood.blend_le hb ((h 1 le_rfl 0 (by decide)).sound hy)
      ((h 1 le_rfl 1 le_rfl).sound hy))

def PaperDominated (y z : Row) := ∃ d r, PaperGood y d r ∧ ∀ c < 15, z c ≤ r c

theorem PaperDominated.mono_le {y z u : Row} (h : PaperDominated y z)
    (e : ∀ c < 15, u c ≤ z c) : PaperDominated y u := by
  obtain ⟨d,r,hr,hzr⟩ := h
  exact ⟨d,r,hr,fun c hc => (e c hc).trans (hzr c hc)⟩

theorem PaperAmplitude.sound {y : Row} {A : Tensor} (h : PaperAmplitude y A)
    (hy : Bounds y) {t x b : ℝ} (ht : UnitPt t) (hx : UnitPt x) (hb : UnitPt b) :
    PaperDominated y (poly A t x b) := by
  induction h generalizing t with
  | @full A group =>
    obtain ⟨d,_,test⟩ := group
    refine ⟨d,poly A t x b,?_,fun _ _ => le_rfl⟩
    exact PaperGood.curve_le (p := fun k => square x b (row A k)) ht
      (fun k hk => PapercornerGood hy hx hb (test k hk))
  | @chord A B lift group =>
    obtain ⟨d,_,test⟩ := group
    refine ⟨d,_,PaperGood.blend_le ht (PapercornerGood hy hx hb (test 0 (by decide)))
      (PapercornerGood hy hx hb (test 1 le_rfl)),?_⟩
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

theorem Paperdual {y p : Row} {A : Tensor} (h : PaperAmplitude y A) (hy : Bounds y)
    {t x b : ℝ} (ht : UnitPt t) (hx : UnitPt x) (hb : UnitPt b)
    (sign : p 4 ≤ 0)
    (controls : ∀ c < 15, 2^38 * p c + (if c = 0 then 1024 else 0) ≤ poly A t x b c) :
    p 13 < 0 ∧ p 14 < 0 ∧ dot (expand false p) y ≤ -(1 / 2^28) := by
  obtain ⟨_,_,hr,le⟩ := h.sound hy ht hx hb
  exact Papermargin hy hr sign (fun c hc => (controls c hc).trans (le c hc))


#print axioms Papermargin
#print axioms PaperAmplitude.sound
#print axioms Paperdual
end L18Finite
