import Unified.Joint104.Bernstein
import Exact9
noncomputable section
namespace Old104Bernstein
open Joint104.Bernstein CertBoxes
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def qcoef (p : Poly) (i : ℕ) : ℚ := ((Joint104.Bernstein.get p i : ℤ) : ℚ) / (unit:ℚ)

structure Rep (p : Poly) (n : ℕ) (a : ℕ → ℚ) : Prop where
  len : p.length = n
  val : ∀ i, qcoef p i = a i

def read (w : List ℤ) (k : ℕ) : Poly :=
  ((w.drop (18*k)).take 18).map (fun z => z * (factor:ℤ))

theorem unit_pos : 0 < unit := by norm_num [unit,factor]

theorem read_rep (b : Box) (hw : b.data.length = 90) {k : ℕ} (hk : k < 5) :
    Rep (read b.data k) 18 (Initial9.c b k) := by
  constructor
  · simp only [read,List.length_map,List.length_take,List.length_drop,hw]
    omega
  · intro i
    unfold qcoef Joint104.Bernstein.get read Initial9.c
    rw [List.getElem?_map,List.getElem?_take,List.getElem?_drop]
    by_cases hi : i < 18
    · rw [ite_eq_left hi,ite_eq_left hi]
      cases he : b.data[18*k+i]? with
      | none => simp
      | some z =>
        simp only [Option.map_some,Option.getD_some,Int.cast_mul,Int.cast_natCast,unit,
          Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
        exact mul_div_mul_right _ _ (by norm_num [factor])
    · simp [hi]

theorem map_at {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) {i : ℕ} {a : α} (ha : xs[i]? = some a) :
    f a = ys[i]? := by
  have h' := List.mapM_eq_some_iff_forall₂.mp h
  clear h
  induction h' generalizing i with
  | nil => simp at ha
  | @cons x y xs ys hxy _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at ha
      subst a
      exact hxy
    | succ i => exact ih (by simpa using ha : xs[i]? = some a)

theorem map_length {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) : ys.length = xs.length :=
  (List.mapM_eq_some_iff_forall₂.mp h).length_eq.symm

theorem exact_div {z : ℤ} {n : ℕ} {v : ℤ} (h : exactDiv z n = some v) :
    (v:ℚ) * n = (z:ℚ) := by
  unfold exactDiv at h
  split at h
  · next ha =>
    obtain rfl := Option.some.inj h
    exact_mod_cast Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero ha.2)
  · contradiction

theorem range_div {z : ℕ → ℤ} {n d : ℕ} {p : Poly}
    (h : (List.range n).mapM (fun i => exactDiv (z i) d) = some p)
    {i : ℕ} (hi : i < n) :
    ((Joint104.Bernstein.get p i : ℤ):ℚ) * d = (z i:ℚ) := by
  have hm := map_at h (List.getElem?_range hi)
  have hl := map_length h
  rw [List.length_range] at hl
  rw [List.getElem?_eq_getElem (by omega : i < p.length)] at hm
  rw [Joint104.Bernstein.get,List.getElem?_eq_getElem (by omega : i < p.length),Option.getD_some]
  exact exact_div hm

theorem qzero {p : Poly} {i : ℕ} (h : p.length ≤ i) : qcoef p i = 0 := by
  simp [qcoef,Joint104.Bernstein.get,List.getElem?_eq_none h]

theorem Rep.zero {p : Poly} {n : ℕ} {a : ℕ → ℚ} (h : Rep p n a)
    {i : ℕ} (hi : n ≤ i) : a i = 0 := by
  rw [← h.val]
  exact qzero (h.len.trans_le hi)

theorem elevate_rep {p q : Poly} {n : ℕ} {a : ℕ → ℚ}
    (hp : Rep p n a) (hn : 0 < n) (h : elevate p = some q) :
    Rep q (n+1) (Initial9.liftQ n a 1 0) := by
  unfold elevate at h
  simp only [hp.len] at h
  have hq : q.length = n+1 := by simpa only [List.length_range] using map_length h
  refine ⟨hq,?_⟩
  intro i
  by_cases hi : i < n+1
  · have eq := range_div h hi
    push_cast [Nat.cast_sub (by omega : i ≤ n)] at eq
    rw [Initial9.liftQ,← hp.val,← hp.val,eq_div_iff (by positivity : (n:ℚ) ≠ 0)]
    unfold qcoef
    rw [div_mul_eq_mul_div,eq]
    ring
  · rw [qzero (by omega),Initial9.liftQ,hp.zero (by omega : n ≤ i),
        hp.zero (by omega : n ≤ i-1)]
    ring

theorem derivative_rep {p q : Poly} {n : ℕ} {a : ℕ → ℚ}
    (hp : Rep p n a) (hn : 0 < n) (h : D p = some q) :
    Rep q (n+1) (Initial9.liftQ n a 0 (-1)) := by
  unfold D at h
  simp only [hp.len] at h
  have hq : q.length = n+1 := by simpa only [List.length_range] using map_length h
  refine ⟨hq,?_⟩
  intro i
  by_cases hi : i < n+1
  · have eq := range_div h hi
    push_cast [Nat.cast_sub (by omega : i ≤ n)] at eq
    rw [Initial9.liftQ,← hp.val,← hp.val,eq_div_iff (by positivity : (n:ℚ) ≠ 0)]
    unfold qcoef
    rw [div_mul_eq_mul_div,eq]
    ring
  · rw [qzero (by omega),Initial9.liftQ,hp.zero (by omega : n ≤ i),
        hp.zero (by omega : n ≤ i-1)]
    ring

end Old104Bernstein
