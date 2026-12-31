import Unified.Local19.Rounding

/-! Block one of cert-instance-proof (25b7dffd). The index is one-based.
Signed positions refer to the file order, before transposing the axes. -/

noncomputable section

namespace Unified.Local19

abbrev FileArray (α : Type) :=
  Fin 55 → Fin 22 → Fin 20 → Fin 13 → Fin 19 → α

def serial (r : Fin 55) (k : Fin 22) (i : Fin 20) (j : Fin 13) (l : Fin 19) : ℕ :=
  ((((r.val * 22 + k.val) * 20 + i.val) * 13 + j.val) * 19 + l.val) + 1

theorem serial_bounds (r : Fin 55) (k : Fin 22) (i : Fin 20) (j : Fin 13) (l : Fin 19) :
    1 ≤ serial r k i j l ∧ serial r k i j l ≤ 5977400 := by
  unfold serial
  omega

private theorem split_digit {a b n : ℕ} {u v : Fin n}
    (h : a * n + u.val = b * n + v.val) : a = b ∧ u = v := by
  have huv : u = v := by
    apply Fin.ext
    simpa [Nat.add_mod, Nat.mod_eq_of_lt u.isLt, Nat.mod_eq_of_lt v.isLt] using
      congrArg (· % n) h
  subst v
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) (Nat.add_right_cancel h), rfl⟩

theorem serial_injective {r r' : Fin 55} {k k' : Fin 22} {i i' : Fin 20}
    {j j' : Fin 13} {l l' : Fin 19} (h : serial r k i j l = serial r' k' i' j' l') :
    r = r' ∧ k = k' ∧ i = i' ∧ j = j' ∧ l = l' := by
  unfold serial at h
  obtain ⟨h1, hl⟩ := split_digit (Nat.add_right_cancel h)
  obtain ⟨h2, hj⟩ := split_digit h1
  obtain ⟨h3, hi⟩ := split_digit h2
  obtain ⟨h4, hk⟩ := split_digit h3
  exact ⟨Fin.ext h4, hk, hi, hj, hl⟩

/-- Panel r is positive panel r.val+1. The parser must supply the
distinctness and panel-membership checks on the literal signed entries. -/
structure BlockOne where
  codes : Fin 55 → List ℤ
  unique : ∀ r, ((codes r).map Int.natAbs).Nodup
  valid : ∀ r z, z ∈ codes r → ∃ k i j l, z.natAbs = serial r k i j l

def BlockOne.sign (b : BlockOne) (r : Fin 55) (n : ℕ) : ℤ :=
  if (n : ℤ) ∈ b.codes r then 1 else if -(n : ℤ) ∈ b.codes r then -1 else 0

theorem BlockOne.sign_negative (b : BlockOne) {r : Fin 55} {n : ℕ} (hn : 0 < n)
    (hz : -(n : ℤ) ∈ b.codes r) : b.sign r n = -1 := by
  have hm : (n : ℤ) ∉ b.codes r := by
    intro hp
    have he := (List.inj_on_of_nodup_map (b.unique r)) hp hz (by simp)
    omega
  simp [sign, hm, hz]

def BlockOne.table (b : BlockOne) (z : FileArray ℤ) : TableArray ℤ :=
  fun r k j l i =>
    (z r k i j l + 2 ^ 397) / 2 ^ 398 + b.sign r (serial r k i j l)

/-- The test and the transform share this one table, with β before the
basis index. No per-box adjustment is allowed. -/
structure TestedTable where
  block : BlockOne
  z : FileArray ℤ
  err : FileArray ℤ
  size : ∀ r k i j l, |block.table z r k j l i| < 2 ^ 52
  guard : ∀ r k i j l,
    |z r k i j l - 2 ^ 398 * block.table z r k j l i| + err r k i j l < 2 ^ 398

def TestedTable.shared (T : TestedTable) (q y : TableArray ℝ)
    (hd : ∀ r k i j l, encloses448 (T.z r k i j l) (T.err r k i j l) (q r k j l i))
    (hy : ∀ r k j l i, |y r k j l i - q r k j l i| ≤ 1 / 10 ^ 15) : SharedTable where
  entries := T.block.table T.z
  basis := y
  nodal r k j l i := table_nodal (hd r k i j l) (T.guard r k i j l) (hy r k j l i)

end Unified.Local19
