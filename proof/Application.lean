import TensorMap
import BracketTable
import Zero
noncomputable section
open CertConversion CertTree Unified.Theory06 Unified.Local19 SHEUnified.R1
namespace CertApply
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {X Y : Panel} {M : ℝ} {t : Tree} {A : Tensor} {T : Net}
variable {x β u w v : ℝ} {j : ℕ}

structure Upper (X Y : Panel) (M V : ℝ) (j : ℕ) (T : Net)
    (B : ℕ → ℕ → ℕ → ℝ) : Prop where
  ok : ∀ k ≤ 21, ∀ i ≤ X.n-1, ∀ l ≤ Y.n-1,
    ⌈2^38*B k i l⌉ + adj X Y M + ⌈2^38*V⌉ + (if j = 0 then 1024 else 0) ≤ T k j i l

theorem positive_leaf {D : TableArray ℤ} (test : CertRoot.Test D)
    (r : Fin 55) (p : BoxRow X Y) (f : ControlFamily M)
    (hn : 0 < X.n-1) (hm : 0 < Y.n-1) (hj : j < 15)
    (hx : x ∈ X.interval) (hb : β ∈ Y.interval) (hv : v ∈ (positivePanel r).interval)
    (h : AtLeaf t (localPt X x) (localPt Y β) A u w) (ok : Pass (X.n-1) (Y.n-1) T t)
    (hs : Upper X Y M 0 j T (convert3 (positivePanel r) X Y
      (fun i l => p.read f (matrixTable (CertRoot.pass test)) r (X.point i) (Y.point l)))) :
    p.value f v x β + (if j = 0 then 1/2^28 else 0) ≤
      poly A (localPt (positivePanel r) v) u w j / 2^38 := by
  let W := convert3 (positivePanel r) X Y
    (fun i l => p.read f (matrixTable (CertRoot.pass test)) r (X.point i) (Y.point l))
  refine guarded_leaf hn hm hj (unit_mem hv) (unit_mem hx) (unit_mem hb) h ok
    X Y M 0 W W ?_ (fun _ _ _ _ _ _ => le_rfl) hs.ok
  unfold W
  erw [convert3_eval (positivePanel r) X Y (fun i l => p.read f (matrixTable (CertRoot.pass test)) r (X.point i) (Y.point l)) v x β rfl,zero_add]
  exact CertOrdinary.matrix_envelope p f (CertRoot.pass test) r hx hb hv

open CertZero
theorem zero_leaf (ha : 0 ≤ M)
    (B D : ℕ → ℕ → ℝ) (L N : ℕ → ℝ) (hj : j < 15)
    (hx' : X.interval ⊆ globalX.interval) (hb' : Y.interval ⊆ globalBeta.interval)
    (disc : ParameterDiscs X Y (CertRows.coeff (fields B D) j 0) (2^14*M))
    (hx : x ∈ X.interval) (hb : β ∈ Y.interval)
    (hv : 0 ≤ v) (hu : v ≤ 1/2^30)
    (hl : ∀ i < 17, 0 ≤ L i)
    (hL : ∀ i < 17, ∀ k < 19, |B i (k+1)-B i k| ≤ L i)
    (hm : ∀ i < 9, 0 ≤ N i) (hd : ∀ i < 9, D i 0 = 0)
    (h : ∀ i < 9, ∀ k, 1 ≤ k → k ≤ 19 → 19*|D i k|/(k:ℝ) ≤ N i)
    (hnx : 0 < X.n-1) (hny : 0 < Y.n-1)
    (leaf : AtLeaf t (localPt X x) (localPt Y β) A u w) (ok : Pass (X.n-1) (Y.n-1) T t)
    (hs : Upper X Y M (CertRows.err (variation B L N (1/2^30)) j) j T
      (fun _ => convert2 X Y (fun i l => CertRows.coeff (fields B D) j 0 (X.point i) (Y.point l)))) :
    CertRows.coeff (fields B D) j v x β + (if j = 0 then 1/2^28 else 0) ≤
      poly A (v*2^30) u w j / 2^38 := by
  let W := fun _ : ℕ => convert2 X Y
    (fun i l => CertRows.coeff (fields B D) j 0 (X.point i) (Y.point l))
  have hv' : UnitPt (v*2^30) := ⟨by positivity,by linarith⟩
  refine guarded_leaf hnx hny hj hv' (unit_mem hx) (unit_mem hb) leaf ok
    X Y M _ W W ?_ (fun _ _ _ _ _ _ => le_rfl) hs.ok
  unfold W CertTree.fit
  rw [constant,convert2_eval]
  exact fifteen_zero ha B D L N j hj hx' hb' disc hx hb hv hu hl hL hm hd h

#print axioms positive_leaf
#print axioms zero_leaf
end CertApply
