import Tree
import OrdinaryTable
noncomputable section
open Unified.Theory06 Unified.Local19
namespace CertTree
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option exponentiation.threshold 512

def adj (X Y : Panel) (M : ℝ) : ℤ :=
  ⌈2^38 * envelope X Y M (2/10^12)⌉ -
  ⌊2^38 * 12*M*X.cost*Y.cost*7*45/10^14⌋

theorem adj_sound (X Y : Panel) (M : ℝ) :
    2^38 * envelope X Y M tableTolerance ≤ (adj X Y M : ℝ) := by
  unfold adj
  rw [Int.cast_sub]
  refine le_trans ?_ (sub_le_sub (Int.le_ceil _) (Int.floor_le _))
  unfold envelope tableTolerance
  exact le_of_eq (by ring)

theorem round_root (X Y : Panel) (M V b U : ℝ) (hb : b ≤ U) (j : ℕ) :
    2^38*b + (2^38*(V+envelope X Y M tableTolerance)+(if j = 0 then 1024 else 0)) ≤
      ((⌈2^38*U⌉ + adj X Y M + ⌈2^38*V⌉ + (if j = 0 then 1024 else 0) : ℤ):ℝ) := by
  push_cast
  split_ifs <;> linarith only [hb,Int.le_ceil ((2:ℝ)^38*U),Int.le_ceil ((2:ℝ)^38*V),adj_sound X Y M]

theorem lift (n : ℕ) (t : ℝ) (f : ℕ → ℝ) (δ : ℝ) :
    curve n t (fun i => 2^38*f i + δ) = 2^38*curve n t f + δ := by
  simpa only [one_mul,constant] using linear n t (2^38) 1 f (fun _ => δ)

theorem bound_curve {n : ℕ} {t δ : ℝ} (ht : UnitPt t) (f g : ℕ → ℝ)
    (h : ∀ i ≤ n, 2^38*f i + δ ≤ g i) :
    2^38*curve n t f + δ ≤ curve n t g := by
  rw [← lift]
  exact Unified.Theory06.mono ht h

def fit (n m : ℕ) (v x y : ℝ) (B : ℕ → ℕ → ℕ → ℝ) :=
  curve 21 v (fun k => curve n x (fun i => curve m y (B k i)))

theorem guarded_leaf {t : Tree} {A : Tensor} {n m c : ℕ} {T : Net} {x y u w v P : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hc : c < 15) (hv : UnitPt v)
    (hx : UnitPt x) (hy : UnitPt y) (h : AtLeaf t x y A u w) (ok : Pass n m T t)
    (X Y : Panel) (M V : ℝ) (B U : ℕ → ℕ → ℕ → ℝ)
    (err : |P-fit n m v x y B| ≤ V+envelope X Y M tableTolerance)
    (hu : ∀ k ≤ 21, ∀ i ≤ n, ∀ j ≤ m, B k i j ≤ U k i j)
    (hs : ∀ k ≤ 21, ∀ i ≤ n, ∀ j ≤ m,
      ⌈2^38*U k i j⌉ + adj X Y M + ⌈2^38*V⌉ +
        (if c = 0 then 1024 else 0) ≤ T k c i j) :
    P + (if c = 0 then 1/2^28 else 0) ≤ poly A v u w c / 2^38 := by
  refine physical hn hm hc hv h ok _ err ?_
  rw [mul_add,add_assoc]
  apply bound_curve hv
  intro k hk
  apply bound_curve hx
  intro i hi
  apply bound_curve hy
  intro j hj
  exact (round_root X Y M V _ _ (hu k hk i hi j hj) c).trans
    (Int.cast_le.mpr (hs k hk i hi j hj))
#print axioms adj_sound
#print axioms round_root
#print axioms lift
#print axioms bound_curve
#print axioms guarded_leaf
end CertTree
