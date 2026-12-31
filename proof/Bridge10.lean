import Raw10
open Unified.Local19 Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
open CertBoxes CertOps CertBatch CertConversion CertStream CertDisc CertTree CertOrdered SHEUnified.R1
noncomputable section
open Initial9 CertPaper CertOrdinary
namespace Guard10
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 512

theorem wide (a b : Interval) (ha : S ≤ a.lo) (hb : 0 < b.lo)
    (ea : a.lo ≤ a.hi) (eb : b.lo ≤ b.hi) : 0 < (mul a b).lo := by
  have s : 0 < S := by decide
  have aux (x y : ℤ) (hx : S ≤ x) (hy : 0 < y) : S ≤ x*y :=
    hx.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (show 1 ≤ y by omega) (s.le.trans hx))
  change 0 < min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)) / S
  apply Int.add_one_le_iff.mp
  apply (Int.le_ediv_iff_mul_le s).mpr
  simpa only [zero_add,one_mul] using le_min
    (le_min (aux _ _ ha hb) (aux _ _ ha (hb.trans_le eb)))
    (le_min (aux _ _ (ha.trans ea) hb) (aux _ _ (ha.trans ea) (hb.trans_le eb)))

theorem safeScale {x y : ℝ} (a : Encl x) (b : Encl y)
    (h : 0 < a.val.lo) (g : b.val.hi ≤ S) : safe (mult two (scale a b)) := by
  have s : 0 < S := by decide
  have l : S ≤ (sub two.val b.val).lo := by
    change S ≤ 2*S + -b.val.hi
    omega
  have t : 0 < (scale a b).val.lo :=
    wide (sub two.val b.val) a.val l h (ordered (sub_mem two.mem b.mem)) (ordered a.mem)
  exact Or.inl (wide two.val (scale a b).val (by change S ≤ 2*S;omega)
    t (ordered two.mem) (ordered (scale a b).mem))

theorem prod_val (X : Panel) (p : ∀ i, Encl (X.point i)) (a : Fin X.n → Interval)
    (he : ∀ j, (p j).val = a j) (i : Fin X.n) :
    (factors X (p i) p i).val = product a i := by
  change accumulate (fun j => sub (p i).val (p j).val) one (other i) = _
  simp only [he,product]

def origin : Encl 0 := ⟨point 0,by simpa using point_mem 0⟩
def ep {x : ℝ} (k m : ℕ) (hm : 0 < m) (hx : x = (k:ℝ)/m) : Encl x := by
  refine ⟨rat k m,?_⟩
  rw [hx]
  have h := divInt_mem (point_mem k) (by exact_mod_cast hm : (0:ℤ) < m)
  push_cast at h
  exact h

def xNodes (j : Fin globalX.n) : Encl (globalX.point j) :=
  CertRoot.panel globalX (ep 1 3 (by decide) (by norm_num [globalX]))
    (ep 1633 4000 (by decide) (by norm_num [globalX])) j
def yNodes (j : Fin globalBeta.n) : Encl (globalBeta.point j) :=
  CertRoot.panel globalBeta origin (ep 1 2 (by decide) (by norm_num [globalBeta])) j

theorem x_exact (i : Fin globalX.n) : safe (factors globalX (xNodes i) xNodes i) := by
  have g : ∀ j, (xNodes j).val = dx j := by
    intro j
    exact reduction (n := 13) (by unfold Allowed;decide) j
      (ep (x := globalX.lo) 1 3 (by decide) (by norm_num [globalX]))
      (ep (x := globalX.hi) 1633 4000 (by decide) (by norm_num [globalX]))
  unfold safe
  rw [prod_val globalX xNodes dx g i]
  exact of_decide_eq_true (prodX i)
theorem y_exact (i : Fin globalBeta.n) : safe (factors globalBeta (yNodes i) yNodes i) := by
  have g : ∀ j, (yNodes j).val = dy j := by
    intro j
    exact reduction (n := 19) (by unfold Allowed;decide) j origin
      (ep (x := globalBeta.hi) 1 2 (by decide) (by norm_num [globalBeta]))
  unfold safe
  rw [prod_val globalBeta yNodes dy g i]
  exact of_decide_eq_true (prodY i)
def nd (X : Panel) (i : Fin X.n) : Encl (unit X i) := CertRoot.panelPoint origin e1 i
def sep (X : Panel) := ∀ i j : Fin X.n, i ≠ j → safe (minus (nd X i) (nd X j))
def ends (X : Panel) (h : sep X) (i j : Fin X.n) :
    Encl (endpoints (unit X) i j).1 × Encl (endpoints (unit X) i j).2 := by
  by_cases he : i = j
  · subst j
    simp only [endpoints,sub_self,div_zero]
    exact ⟨e0,e0⟩
  exact ⟨ratio (opp (nd X j)) _ (h i j he),ratio (minus e1 (nd X j)) _ (h i j he)⟩
def col (X : Panel) (h : sep X) (i : Fin X.n) (k : ℕ) : Encl (column (unit X) i k) :=
  liftFold (f := endpoints (unit X) i) (ends X h i) 0 (a := fun _ => 1) (fun _ => e1) (other i) k

theorem separate (X : Panel) (hn : 3 ≤ X.n ∧ X.n ≤ 16 ∨ X.n = 22) : sep X := by
  have allowedX : Allowed X.n := hn.imp_right Or.inr
  have ndval (i : Fin X.n) : (nd X i).val = un X.n i := by
    exact reduction allowedX i origin e1
  intro i j h
  change 0 < (sub (nd X i).val (nd X j).val).lo ∨ (sub (nd X i).val (nd X j).val).hi < 0
  rw [ndval i,ndval j]
  exact of_decide_eq_true (split_unit hn i j h)
end Guard10
