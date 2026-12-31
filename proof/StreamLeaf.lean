import Events
open CertConversion CertTree Unified.Theory06 Unified.Local19 SHEUnified.R1 CertZero
open CertBoxes CertLiteral Finset
noncomputable section
namespace CertStream
set_option maxHeartbeats 2700000
set_option maxRecDepth 8192

def B (b : Box) (i : ℕ) : ℕ → ℝ :=
  if h : i < 9 then A19 b ⟨i,h⟩ else
    if g : i < 17 then J19 b ⟨i-9,by omega⟩ else 0
def d (b : Box) (i : ℕ) : ℕ → ℝ :=
  if h : i < 9 then DA19 b ⟨i,h⟩ else 0
theorem dz (b : Box) (i : ℕ) (hi : i < 9) : d b i 0 = 0 := by
  unfold d
  rw [dif_pos hi]
  generalize (⟨i,hi⟩ : Fin 9) = k
  fin_cases k <;> simp [DA19,first,second,lift18,lift17,coefB,CertSign.coef]

def jump (b : Box) (i : ℕ) (k : Fin 19) := |B b i (k.val+1)-B b i k.val|
def slope (b : Box) (i : ℕ) (k : Fin 19) :=
  19*|d b i (k.val+1)| / ((k.val+1:ℕ):ℝ)
def L (b : Box) (i : ℕ) := univ.sup' univ_nonempty (jump b i)
def N (b : Box) (i : ℕ) := univ.sup' univ_nonempty (slope b i)
theorem lm (b : Box) (i k : ℕ) (hk : k < 19) :
    |B b i (k+1)-B b i k| ≤ L b i :=
  le_sup' (jump b i) (mem_univ (⟨k,hk⟩ : Fin 19))
theorem nm (b : Box) (i k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 19) :
    19*|d b i k|/(k:ℝ) ≤ N b i := by
  cases k with
  | zero => omega
  | succ k => exact le_sup' (slope b i) (mem_univ (⟨k,by omega⟩ : Fin 19))

variable {α : Type} {ok : TailTest α} {s : List (Event α)}
variable {X Y : Panel} {t : Tree} {A : Tensor} {T : Net}
variable {x β u w v : ℝ} {j : ℕ}

theorem literal_zero (i : ℕ) (hi : i < 35) (hj : j < 15)
    (hx' : X.interval ⊆ globalX.interval) (hb' : Y.interval ⊆ globalBeta.interval)
    (disc : ParameterDiscs X Y (CertRows.coeff (fields (B (box i)) (d (box i))) j 0)
      (2^14*M (box i)))
    (hx : x ∈ X.interval) (hb : β ∈ Y.interval)
    (hv : 0 ≤ v) (hu : v ≤ 1/2^30)
    (hnx : 0 < X.n-1) (hny : 0 < Y.n-1)
    (leaf : AtLeaf t (localPt X x) (localPt Y β) A u w)
    (read : Read ok (X.n-1) (Y.n-1) T s t)
    (hs : Rounded X Y (M (box i)) (CertRows.err
      (variation (B (box i)) (L (box i)) (N (box i)) (1/2^30)) j) j T
      (fun _ => convert2 X Y (fun k l => CertRows.coeff (fields (B (box i)) (d (box i)))
        j 0 (X.point k) (Y.point l)))) :
    CertRows.coeff (fields (B (box i)) (d (box i))) j v x β + (if j = 0 then 1/2^28 else 0) ≤
      poly A (v*2^30) u w j / 2^38 := by
  have ha := (M_bounds i hi).1
  exact CertApply.zero_leaf (by linarith : 0 ≤ M (box i)) (B (box i)) (d (box i))
    (L (box i)) (N (box i)) hj hx' hb' disc hx hb hv hu
    (fun k _ => (abs_nonneg _).trans (lm _ k 0 (by decide))) (fun k _ => lm _ k)
    (fun k _ => le_trans (by positivity) (nm (box i) k 1 le_rfl (by decide))) (dz _)
    (fun k _ => nm _ k) hnx hny leaf (sound read) (upper hs)

variable {M : ℝ}
theorem positive_leaf {D : TableArray ℤ} (test : CertDown.Test D)
    (r : Fin 55) (p : BoxRow X Y) (f : ControlFamily M)
    (hn : 0 < X.n-1) (hm : 0 < Y.n-1) (hj : j < 15)
    (hx : x ∈ X.interval) (hb : β ∈ Y.interval) (hv : v ∈ (positivePanel r).interval)
    (h : AtLeaf t (localPt X x) (localPt Y β) A u w) (read : Read ok (X.n-1) (Y.n-1) T s t)
    (hs : Rounded X Y M 0 j T (convert3 (positivePanel r) X Y
      (fun i l => p.read f (matrixTable (CertDown.pass test)) r (X.point i) (Y.point l)))) :
    p.value f v x β + (if j = 0 then 1/2^28 else 0) ≤
      poly A (localPt (positivePanel r) v) u w j / 2^38 := by
  let W := convert3 (positivePanel r) X Y
    (fun i l => p.read f (matrixTable (CertDown.pass test)) r (X.point i) (Y.point l))
  refine guarded_leaf hn hm hj (unit_mem hv) (unit_mem hx) (unit_mem hb) h (sound read)
    X Y M 0 W W ?_ (fun _ _ _ _ _ _ => le_rfl) (upper hs).ok
  unfold W
  erw [convert3_eval (positivePanel r) X Y (fun i l => p.read f (matrixTable (CertDown.pass test)) r (X.point i) (Y.point l)) v x β rfl,zero_add]
  exact CertOrdinary.matrix_envelope p f (CertDown.pass test) r hx hb hv


#print axioms literal_zero
#print axioms positive_leaf
end CertStream
