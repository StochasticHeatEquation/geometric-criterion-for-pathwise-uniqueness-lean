import SHEUnified.R1.MatrixTable

noncomputable section
namespace V19Table
open Unified.Local19 SHEUnified.R1
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def small (p : SmallRow) : ℕ := p.1.val*19+p.2.val
def late (p : LastRow) : ℕ := p.1.val*19+p.2.val
def joint : JointRow → ℕ
  | .inl i => i.val
  | .inr p => 32 + late p

theorem small_lt (p : SmallRow) : small p < 1710 := by
  unfold small; omega

theorem late_lt (p : LastRow) : late p < 475 := by
  unfold late; omega

theorem joint_lt (p : JointRow) : joint p < 507 := by
  cases p with
  | inl i => exact Nat.lt_trans (show joint (.inl i) < 32 from i.isLt) (by decide)
  | inr p => rw [joint]; have := late_lt p; omega

theorem sum_by_index {I : Type} [Fintype I] {n : ℕ}
    (E : I ≃ Fin n) (ix : I → ℕ) (h : ∀ p, (E p).val = ix p) (f : ℕ → ℤ) :
    (∑ p, f (ix p)) = ((List.range n).map f).sum := by
  have r := Fintype.sum_equiv E (fun p => f (ix p)) (fun p => f p.val)
    (fun p => congrArg f (h p).symm)
  rw [r, Fin.sum_univ_eq_sum_range, ← List.sum_toFinset f List.nodup_range]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext i
  simp

theorem small_sum (f : ℕ → ℤ) :
    (∑ p : SmallRow, f (small p)) = ((List.range 1710).map f).sum := by
  apply sum_by_index (finProdFinEquiv (m := 90) (n := 19))
  intro p
  simp [small,finProdFinEquiv]; omega

theorem joint_sum (f : ℕ → ℤ) :
    (∑ p : JointRow, f (joint p)) = ((List.range 507).map f).sum := by
  let e : JointRow ≃ Fin 507 :=
    (Equiv.sumCongr (Equiv.refl (Fin 32))
      (finProdFinEquiv (m:=25) (n:=19))).trans (finSumFinEquiv (m:=32) (n:=475))
  apply sum_by_index e
  intro p
  cases p with
  | inl i => rfl
  | inr p =>
    change 32 + (finProdFinEquiv p).val = 32 + late p
    simp [late,finProdFinEquiv]; omega

def permitted (z : Grid) (e m : ℕ) :=
  z.lo ≤ z.hi ∧ z.hi-z.lo ≤ (e:ℤ) ∧ -(m:ℤ) ≤ z.lo ∧ z.hi ≤ (m:ℤ)

theorem limits_of_permitted {z : Grid} {e m : ℕ} (h : permitted z e m) :
    z.limits e m := by
  unfold permitted at h
  exact ⟨h.2.1, abs_le.mpr ⟨h.2.2.1,h.1.trans h.2.2.2⟩,
    abs_le.mpr ⟨h.2.2.1.trans h.1,h.2.2.2⟩⟩

def spread (z : Grid) := (z.hi-z.lo).toNat
def magnitude (z : Grid) := max z.lo.natAbs z.hi.natAbs
def peak (n : ℕ) (f : ℕ → ℕ) := ((List.range n).map f).foldr max 0

theorem le_peak {j n : ℕ} (hj : j < n) (f : ℕ → ℕ) : f j ≤ peak n f := by
  suffices ∀ (xs : List ℕ) (k : ℕ), k ∈ xs → k ≤ xs.foldr max 0 from
    this _ _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)
  intro xs k
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro h
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem max_limits {z : Grid} {e m : ℕ} (h : spread z ≤ e) (g : magnitude z ≤ m) :
    z.limits e m := by
  unfold spread at h
  unfold magnitude at g
  refine ⟨by omega,?_,?_⟩
  · rw [← Int.natCast_natAbs]; exact_mod_cast (le_max_left _ _).trans g
  · rw [← Int.natCast_natAbs]; exact_mod_cast (le_max_right _ _).trans g

/-- Original lists use exactly one pair per small quadrature index.
    Both integer centers use lower endpoints, including signed terms. -/
theorem zip_center {α β : Type} (cs : List α) (ws : List β)
    (C : α → Grid) (W : β → Grid) (c : ℕ → Grid) (w : ℕ → Grid)
    (a : cs.length = 1710) (b : ws.length = 1710)
    (hc : ∀ j < 1710, ∃ z, cs[j]? = some z ∧ C z = c j)
    (hw : ∀ j < 1710, ∃ z, ws[j]? = some z ∧ W z = w j) :
    (((ws.zip cs).map fun p => (C p.2,W p.1)).map fun p => p.1.lo*p.2.lo).sum =
      ((List.range 1710).map fun i => (c i).lo*(w i).lo).sum := by
  apply congrArg List.sum
  apply List.ext_getElem?
  intro i
  by_cases h : i < 1710
  · obtain ⟨x,hx,ex⟩ := hc i h
    obtain ⟨y,hy,ey⟩ := hw i h
    have hz : (ws.zip cs)[i]? = some (y,x) := List.getElem?_zip_eq_some.mpr ⟨hy,hx⟩
    simp only [List.getElem?_map,hz,List.getElem?_range h,Option.map_some,ex,ey]
  · rw [List.getElem?_eq_none (by simp [a,b];omega),List.getElem?_eq_none (by simp;omega)]

#print axioms small_sum
#print axioms joint_sum
#print axioms zip_center
end V19Table
