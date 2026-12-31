import Batch
open CertStream CertConversion Unified.Local19 Finset SHEUnified.R1
noncomputable section
namespace CertBatch
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
abbrev XY (X Y : Panel) := Fin X.n × Fin Y.n
def parameter (X Y : Panel) (a i : XY X Y) :=
  column (unit X) i.1 a.1.val * column (unit Y) i.2 a.2.val
def cards (X Y : Panel) (i : XY X Y) (x y : ℝ) :=
  X.cardinal x i.1 * Y.cardinal y i.2
theorem flat (X Y : Panel) (f : Fin X.n → Fin Y.n → ℝ) (a : XY X Y) :
    (∑ i : XY X Y, f i.1 i.2 * parameter X Y a i) = convert2 X Y f a.1 a.2 := by
  rw [Fintype.sum_prod_type]
  unfold convert2 convertRow parameter
  apply sum_congr rfl
  intro i _
  rw [sum_mul]
  exact sum_congr rfl fun j _ => by ring

theorem cardinal_fit (X Y : Panel) (f : Fin X.n → Fin Y.n → ℝ) (x y : ℝ) :
    (∑ i : XY X Y, f i.1 i.2 * cards X Y i x y) = fit2 X Y f x y := by
  rw [Fintype.sum_prod_type]
  unfold fit2 cards
  rw [X.fit_sum]
  apply sum_congr rfl
  intro i _
  rw [Y.fit_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [X.cardinal_row,Y.cardinal_row]
  ring

variable {X Y V : Panel} {ρ : Type} [Fintype ρ]
def contracted {f : ρ → Fin X.n → Fin Y.n → ℝ}
    (x : ∀ r (i : XY X Y), Datum (f r i.1 i.2))
    (y : ∀ a i, Datum (parameter X Y a i)) (r : ρ) (a : XY X Y) :
    Datum (convert2 X Y (f r) a.1 a.2) :=
  reindex (flat X Y (f r) a) (product x y r a)

def amplitude {f : ρ → Fin X.n → Fin Y.n → Fin V.n → ℝ}
    (x : ∀ (r : ρ) (a : XY X Y) (k : Fin V.n),
      Datum (convert2 X Y (fun i j => f r i j k) a.1 a.2))
    (y : ∀ (k i : Fin V.n), Datum (column (unit V) i k.val))
    (r : ρ) (a : XY X Y) (k : Fin V.n) :
    Datum (convert3 V X Y (f r) k a.1 a.2) :=
  product (fun t : ρ × XY X Y => x t.1 t.2) y (r,a) k

def globalFit {f : ρ → Fin 13 → Fin 19 → ℝ}
    (x : ∀ r (i : XY globalX globalBeta), Datum (f r i.1 i.2))
    (y : ∀ (a : XY X Y) i, Datum (cards globalX globalBeta i (X.point a.1) (Y.point a.2)))
    (r : ρ) (a : XY X Y) :
    Datum (fit2 globalX globalBeta (f r) (X.point a.1) (Y.point a.2)) :=
  reindex (cardinal_fit globalX globalBeta (f r) _ _) (product x y r a)
#print axioms flat
#print axioms cardinal_fit
#print axioms contracted
#print axioms amplitude
#print axioms globalFit
end CertBatch
