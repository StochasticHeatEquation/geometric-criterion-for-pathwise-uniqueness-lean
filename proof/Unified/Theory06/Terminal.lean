import Unified.Theory06.Bridge

/-! Terminal groups whose individual rows may have different finite partitions
of the ray. The decoded stream is used only through its own support rows and
integer endpoint inequalities. -/
noncomputable section
namespace Unified.Theory06.Packed

structure RowEvidence (y : Row) (d : Bool) (a : ℕ → ℤ) : Prop where
  witness : ∃ v, (∀ j < 15, signed 64 v j = a j) ∧
    (∀ j ∈ [2,3,13,14], signed 64 v j < 0) ∧ Stream y d v 0 1

theorem RowEvidence.tested {y : Row} {d : Bool} {a : ℕ → ℤ}
    (h : RowEvidence y d a) (hy : Bounds y) (sq : y 2 = y 1 ^ 2) :
    Tested y d (fun j => (a j : ℝ)) := by
  obtain ⟨v,link,sg,s⟩ := h.witness
  have neg (j : ℕ) (hj : j ∈ [2,3,13,14]) (lt : j < 15) : (a j : ℝ) < 0 := by
    rw [← link j lt]
    exact_mod_cast sg j hj
  have eq : expand d (entry v) = expand d (fun j => (a j : ℝ)) := by
    funext i
    unfold expand entry
    by_cases hs : slot i < 13
    · rw [link _ (by omega : slot i < 15)]
    · simp [hs]
  refine ⟨⟨neg 2 (by decide) (by decide), neg 3 (by decide) (by decide),
    neg 13 (by decide) (by decide), neg 14 (by decide) (by decide)⟩, ?_⟩
  rw [← eq]
  exact s.decode hy sq

/-- For the full and chord cases the drop decision is shared over 22×4
and 2×4 rows respectively. -/
def Evidence (y : Row) (n : ℕ) (A : Tensor) : Prop :=
  ∃ d : Bool, (d = true ↔ ∃ k ≤ n, ∃ i ≤ 1, ∃ j ≤ 1, 0 ≤ A k i j 4) ∧
    ∀ k ≤ n, ∀ i ≤ 1, ∀ j ≤ 1, RowEvidence y d (A k i j)

theorem Evidence.group_test {y : Row} {n : ℕ} {A : Tensor}
    (h : Evidence y n A) (hy : Bounds y) (sq : y 2 = y 1 ^ 2) : Group y n A := by
  obtain ⟨d,hd,e⟩ := h
  exact ⟨d,hd,fun k hk i hi j hj => (e k hk i hi j hj).tested hy sq⟩

def liftedRows (A : Tensor) : Tensor := fun k i j c =>
  Legacy.chord 21 (fun l => A l i j c) (21*k)

/-- Only the integer tests are checked at the leaves. There is no continuous
control hypothesis in this tree. -/
inductive Replay (y : Row) : Tensor → Prop where
  | maximum {A : Tensor} {r : ℕ → ℤ} {d : Bool} :
      (∀ k ≤ 21, ∀ i ≤ 1, ∀ j ≤ 1, ∀ c < 15, A k i j c ≤ r c) →
      (d = true ↔ 0 ≤ r 4) → RowEvidence y d r → Replay y A
  | full {A} : Evidence y 21 A → Replay y A
  | chord {A} : Evidence y 1 (liftedRows A) → Replay y A
  | bisect {A} : Replay y (halfLo A) → Replay y (halfHi A) → Replay y A

theorem Replay.amplitude {y : Row} {A : Tensor} (h : Replay y A)
    (hy : Bounds y) (sq : y 2 = y 1 ^ 2) : Amplitude y A := by
  induction h with
  | maximum le flag e => exact .maximum le flag (e.tested hy sq)
  | full e => exact .full (e.group_test hy sq)
  | @chord A e =>
    refine .chord ?_ (e.group_test hy sq)
    intro i _ j _ c _ k hk
    exact Legacy.chord_bound (fun l => A l i j c) (by decide : 0 < 21) hk
  | bisect _ _ ihL ihR => exact .bisect ihL ihR

theorem stream_leaf {y P : Row} {A : Tensor} {v u w x β J : ℝ}
    (replay : Replay y A) (hy : Bounds y) (sq : y 2 = y 1 ^ 2)
    (hv : UnitPt v) (hu : UnitPt u) (hw : UnitPt w)
    (hx : 1/3 ≤ x) (hb : β ≤ 1/2) (hp : (2-β)*x + β ≤ 1)
    (sign : (2-β)*x + β ≤ 1 → 0 ≤ J)
    (h5 : P 5 = -2*((2-β)*x)*(119/100)*J)
    (omitted : ∀ i ∈ [2,13,15,16,17,18], P i = 0)
    (controls : ∀ j < 15, P (label j) + (if j = 0 then 1/2^28 else 0) ≤
      poly A v u w j / 2^38) :
    P 19 < 0 ∧ P 20 < 0 ∧ (∑ i ∈ Finset.range 19, P i * y i) ≤ -(1 / 2^28) :=
  certificate_leaf (replay.amplitude hy sq) hy hv hu hw hx hb hp sign h5 omitted controls

#print axioms stream_leaf
end Unified.Theory06.Packed
