import Ordered
open CertStream CertDot Finset Unified.Theory07.Grid
noncomputable section
namespace CertBatch
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
structure Datum (x : ℝ) where
  val : Cell
  ok : Trace val x

def reindex {x y : ℝ} (h : x = y) (v : Datum x) : Datum y := ⟨v.val,h ▸ v.ok⟩
def init {x : ℝ} (w : CertOps.Encl x) (r : ℤ) (h : w.val.hi-w.val.lo ≤ r) : Datum x :=
  ⟨_,.input w.mem h⟩
def diff {x y : ℝ} (u : Datum x) (v : Datum y) : Datum (x-y) := ⟨_,.minus u.ok v.ok⟩
def widenTo {x : ℝ} (u : Datum x) (r : ℤ) (h : u.val.radius ≤ r) : Datum x :=
  ⟨_,.stack u.ok h⟩

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
def limit {ι : Type} [Fintype ι] (f : ι → ℤ) : ℤ :=
  (insert 0 ((Finset.univ : Finset ι).image f)).max' (by simp)
theorem lim {ι : Type} [Fintype ι] (f : ι → ℤ) (i : ι) : f i ≤ limit f := by
  unfold limit
  exact le_max' _ _ (by simp)
def inputs {x : ι → ℝ} (a : ∀ i, CertOps.Encl (x i)) (i : ι) : Datum (x i) :=
  init (a i) (limit (fun l => (a l).val.hi-(a l).val.lo)) (lim _ i)
def stack {x : ι → ℝ} (a : ∀ i, Datum (x i)) (i : ι) : Datum (x i) :=
  widenTo (a i) (limit (fun l => (a l).val.radius)) (lim _ i)

structure Cap {x : ι → ℝ} (a : ∀ i, Datum (x i)) where
  C : ℤ
  E : ℤ
  hc : ∀ i, |(a i).val.center| ≤ C
  he : ∀ i, (a i).val.radius ≤ E

def dot {x y : ι → ℝ} (a : ∀ i, Datum (x i)) (b : ∀ i, Datum (y i))
    (p : Cap a) (q : Cap b) : Datum (∑ i, x i*y i) := by
  let e := (Fintype.equivFin ι).symm
  have h : (∑ i, x (e i)*y (e i)) = ∑ i, x i*y i := e.sum_comp (fun i => x i*y i)
  exact reindex h ⟨_,Trace.dot (fun i => (a (e i)).ok) (fun i => (b (e i)).ok)
    (fun i => p.hc (e i)) (fun i => q.hc (e i)) (fun i => p.he (e i)) (fun i => q.he (e i))⟩

def cap {x : κ → ι → ℝ} (a : ∀ k i, Datum (x k i)) (k : κ) : Cap (a k) where
  C := limit (fun p : κ × ι => |(a p.1 p.2).val.center|)
  E := limit (fun p : κ × ι => (a p.1 p.2).val.radius)
  hc i := lim (fun p : κ × ι => |(a p.1 p.2).val.center|) (k,i)
  he i := lim (fun p : κ × ι => (a p.1 p.2).val.radius) (k,i)

def product {x : κ → ι → ℝ} {y : μ → ι → ℝ}
    (a : ∀ k i, Datum (x k i)) (b : ∀ l i, Datum (y l i)) (k : κ) (l : μ) :
    Datum (∑ i, x k i*y l i) := dot (a k) (b l) (cap a k) (cap b l)
#print axioms inputs
#print axioms product
end CertBatch
