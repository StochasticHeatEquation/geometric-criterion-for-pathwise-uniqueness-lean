import TensorBatch
open CertStream CertConversion Unified.Local19 Finset SHEUnified.R1 CertZero CertBoxes
noncomputable section
namespace CertBatch
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
abbrev Q := Fin 9 ⊕ Fin 8
def key : Q → ℕ := Sum.elim Fin.val (fun i => 9+i.val)
def w (j : Fin 15) (x y : ℝ) (i : Q) := CertStream.weight j x y (key i)
theorem rowDot (F : ℝ → ℝ → ℝ → ℕ → ℝ) (j : Fin 15) (v x y : ℝ) :
    (∑ i : Q, F v x y (key i) * w j x y i) = CertRows.coeff F j v x y := by
  rw [decompose F _ j.isLt,Fintype.sum_sum_type]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun i _ => mul_comm _ _
  · exact sum_congr rfl fun i _ => mul_comm _ _

abbrev AK := Fin 55 × Fin 22
abbrev BK := Fin 5 × Fin 22
def panel (g r : Fin 11) (h : r.val < 5) : Fin 55 :=
  ⟨5*g.val+r.val,by omega⟩
def addr (g : Fin 11) (r : BK) : AK := (⟨5*g.val+r.1.val,by omega⟩,r.2)
def valAt (r : AK) := amplitudeNode r.1 r.2
def b19 (r : AK) (i : Fin 20) :=
  (Nat.choose 19 i.val:ℝ)*valAt r^i.val*(1-valAt r)^(19-i.val)
def tableVal (D : TableArray ℤ) (r : AK) (i : Fin 20) (j : Fin 13) (l : Fin 19) :=
  (D r.1 r.2 j l i:ℝ)/2^50

variable {b : Box} {X Y : Panel} {D : TableArray ℤ}

structure Source (b : Box) (X Y : Panel) (D : TableArray ℤ) where
  base : ∀ (q : Q) (i : Fin 20), Datum (B b (key q) i.val)
  deriv : ∀ (q : Fin 9) (i : Fin 20), Datum (d b q.val i.val)
  basis : ∀ r i, Datum (b19 r i)
  table : ∀ r i (a : XY globalX globalBeta), Datum (tableVal D r i a.1 a.2)
  card : ∀ (a : XY X Y) i, Datum (cards globalX globalBeta i (X.point a.1) (Y.point a.2))
  coeff : ∀ (a : XY X Y) (j : Fin 15) i, Datum (w j (X.point a.1) (Y.point a.2) i)
  params : ∀ a i, Datum (parameter X Y a i)
  amp : ∀ (r : Fin 55) (k i : Fin 22),
    Datum (column (unit (positivePanel r)) i k.val)


def unshifted (s : Source b X Y D) (r : AK) (q : Q) :
    Datum (bernsteinValue (N := 19) (at19 (B b (key q))) (valAt r)) :=
  product s.base s.basis q r

def globalAt (s : Source b X Y D) (g : Fin 11) (r : BK) (a : XY X Y) (i : Fin 20) :
    Datum (fit2 globalX globalBeta (tableVal D (addr g r) i) (X.point a.1) (Y.point a.2)) :=
  globalFit (f := fun t : BK × Fin 20 => tableVal D (addr g t.1) t.2)
    (fun t => s.table (addr g t.1) t.2) s.card (r,i) a

def transform (s : Source b X Y D) (g : Fin 11) (r : BK) (a : XY X Y) (q : Fin 9) :
    Datum (readColumns D (addr g r).1 r.2 (at19 (d b q.val)) (X.point a.1) (Y.point a.2)) :=
  product s.deriv (fun t : BK × XY X Y => globalAt s g t.1 t.2) q (r,a)

def fieldsAt (s : Source b X Y D) (g : Fin 11) (r : BK) (a : XY X Y) (q : Q) :
    Datum (readF b D (addr g r).1 r.2 (X.point a.1) (Y.point a.2) (key q)) := by
  cases q with
  | inl i =>
    unfold readF
    rw [ite_eq_left (show key (.inl i) < 9 from i.isLt)]
    exact diff (unshifted s (addr g r) (.inl i)) (transform s g r a i)
  | inr i =>
    unfold readF
    rw [ite_eq_right (show ¬key (.inr i) < 9 by change ¬9+i.val < 9; omega)]
    exact reindex (value_curve _ _) (unshifted s (addr g r) (.inr i))

def joined (s : Source b X Y D) (g : Fin 11) (r : BK) (a : XY X Y) (q : Q) :
    Datum (readF b D (addr g r).1 r.2 (X.point a.1) (Y.point a.2) (key q)) :=
  stack (fun t : BK × XY X Y × Q => fieldsAt s g t.1 t.2.1 t.2.2) (r,a,q)

def evaluated (s : Source b X Y D) (g : Fin 11) (r : BK) (a : XY X Y) (j : Fin 15) :
    Datum (samples b D j (addr g r).1 X Y a.1 a.2 r.2) :=
  reindex (rowDot (fun _ => readF b D (addr g r).1 r.2) j (valAt (addr g r))
      (X.point a.1) (Y.point a.2))
    (product (fun t : BK => joined s g t a) (s.coeff a) r j)

#print axioms rowDot
#print axioms evaluated
end CertBatch
