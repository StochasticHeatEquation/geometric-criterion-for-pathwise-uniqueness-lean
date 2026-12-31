import Unified.Theory06.Packed
import Unified.Theory06.Parameters

noncomputable section
namespace Unified.Theory06.Packed

abbrev Corners := ℕ → ℕ → ℕ → ℕ

def rows (r : Corners) : List ℕ :=
  [r 0 0 0, r 0 0 1, r 0 1 0, r 0 1 1, r 1 0 0, r 1 0 1, r 1 1 0, r 1 1 1]

def dropFive (rs : List ℕ) := rs.any fun v => decide (0 ≤ signed 64 v 4)
def unpack (r : Corners) : Tensor := fun k i j c => signed 64 (r k i j) c

theorem rows_iff {r : Corners} {v : ℕ} :
    v ∈ rows r ↔ ∃ k ≤ 1, ∃ i ≤ 1, ∃ j ≤ 1, v = r k i j := by
  constructor
  · simp only [rows, List.mem_cons, List.not_mem_nil, or_false]
    rintro (e|e|e|e|e|e|e|e)
    · exact ⟨0,by decide,0,by decide,0,by decide,e⟩
    · exact ⟨0,by decide,0,by decide,1,by decide,e⟩
    · exact ⟨0,by decide,1,by decide,0,by decide,e⟩
    · exact ⟨0,by decide,1,by decide,1,by decide,e⟩
    · exact ⟨1,by decide,0,by decide,0,by decide,e⟩
    · exact ⟨1,by decide,0,by decide,1,by decide,e⟩
    · exact ⟨1,by decide,1,by decide,0,by decide,e⟩
    · exact ⟨1,by decide,1,by decide,1,by decide,e⟩
  · rintro ⟨k,hk,i,hi,j,hj,rfl⟩
    have two (n : ℕ) (h : n ≤ 1) : n = 0 ∨ n = 1 := by omega
    rcases two k hk with rfl|rfl <;> rcases two i hi with rfl|rfl <;>
      rcases two j hj with rfl|rfl <;> simp [rows]

structure Band where
  b : ℕ
  c : ℕ
  data : ℕ

/-- Numerical projection of the eight signs/whole-ray conclusions. Positivity
of b comes separately from the simultaneous stream validation. -/
theorem eight {r : Corners} {xs : List ℕ} {rays : List Band} {y : Row}
    (valid : ∀ x ∈ xs, dot (support x) y ≤ 0)
    (count : rays.length = 8)
    (sg : ∀ v ∈ rows r, ∀ i ∈ [2,3,13,14], signed 64 v i < 0)
    (ok : ∀ z ∈ (rows r).zip rays, 0 < z.2.b ∧
      Affine 0 z.2.b z.2.c 0 (diff (dropFive (rows r)) z.1 xs z.2.data)) :
    Group y 1 (unpack r) := by
  refine ⟨dropFive (rows r), ?_, ?_⟩
  · simp only [dropFive, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨v,hv,h⟩
      obtain ⟨k,hk,i,hi,j,hj,rfl⟩ := rows_iff.mp hv
      exact ⟨k,hk,i,hi,j,hj,h⟩
    · rintro ⟨k,hk,i,hi,j,hj,h⟩
      exact ⟨r k i j,rows_iff.mpr ⟨k,hk,i,hi,j,hj,rfl⟩,h⟩
  intro k hk i hi j hj
  have hv : r k i j ∈ rows r := rows_iff.mpr ⟨k,hk,i,hi,j,hj,rfl⟩
  have hmem : r k i j ∈ ((rows r).zip rays).map Prod.fst := by
    rw [List.map_fst_zip (by simp [rows, count])]
    exact hv
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp hmem
  obtain ⟨hb,ha⟩ := ok z hz
  rw [eq] at ha
  exact whole xs valid (sg _ hv) ⟨z.2.b,z.2.c,z.2.data,hb,ha⟩

/-- One chord group, combining the integer chord inequalities and the actual
eight-row order with the continuous test. No assumptions on unlisted rays. -/
theorem eight_dual {A : Tensor} {r : Corners} {xs : List ℕ} {rays : List Band}
    {y p : Row} {t x b : ℝ}
    (hy : Bounds y) (ht : UnitPt t) (hx : UnitPt x) (hb : UnitPt b)
    (valid : ∀ z ∈ xs, dot (support z) y ≤ 0) (count : rays.length = 8)
    (sg : ∀ v ∈ rows r, ∀ i ∈ [2,3,13,14], signed 64 v i < 0)
    (ok : ∀ z ∈ (rows r).zip rays, 0 < z.2.b ∧
      Affine 0 z.2.b z.2.c 0 (diff (dropFive (rows r)) z.1 xs z.2.data))
    (ch : ∀ i ≤ 1, ∀ j ≤ 1, ∀ c < 15, ∀ k ≤ 21, 21*A k i j c ≤
      (21-(k:ℤ))*unpack r 0 i j c + k*unpack r 1 i j c)
    (sign : p 4 ≤ 0)
    (controls : ∀ c < 15, 2^38*p c + (if c = 0 then 1024 else 0) ≤ poly A t x b c) :
    p 13 < 0 ∧ p 14 < 0 ∧ dot (expand false p) y ≤ -(1 / 2^28) :=
  dual (.chord ch (eight valid count sg ok)) hy ht hx hb sign controls

#print axioms eight_dual
end Unified.Theory06.Packed
