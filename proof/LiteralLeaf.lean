import FamilyFit
import Mass
open CertConversion CertTree Unified.Theory06 Unified.Local19 SHEUnified.R1
open CertBoxes CertLiteral
noncomputable section
namespace CertStream
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable {α : Type} {ok : TailTest α} {s : List (Event α)}
variable {X Y : Panel} {t : Tree} {A : Tensor} {T : Net}
variable {x β u w v : ℝ} {j : ℕ} {D : TableArray ℤ}

structure Discs (X Y : Panel) (j : ℕ) where
  subX : X.interval ⊆ globalX.interval
  subY : Y.interval ⊆ globalBeta.interval
  firstX : ∀ y ∈ Y.interval, MultiplierDiscs X.interval (fun i x => wa j x y i) 0.28 250
  firstY : ∀ x ∈ X.interval, MultiplierDiscs Y.interval (fun i y => wa j x y i) 0.8 250
  secondX : ∀ y ∈ Y.interval, MultiplierDiscs X.interval (fun i x => wd j x y i) 0.28 40
  secondY : ∀ x ∈ X.interval, MultiplierDiscs Y.interval (fun i y => wd j x y i) 0.8 40

def resolved (hj : j < 15) (p : Discs X Y j) : Analytic X Y j :=
  ⟨p.subX,p.subY,fun _ hx _ hy =>
    (mass_bound j hj (p.subX hx) (p.subY hy)).trans (by norm_num),
    p.firstX,p.firstY,p.secondX,p.secondY⟩

def samples (b : Box) (D : TableArray ℤ) (j : ℕ) (r : Fin 55) (X Y : Panel)
    (i : Fin X.n) (l : Fin Y.n) (k : Fin 22) :=
  node b D r k j (amplitudeNode r k) (X.point i) (Y.point l)

theorem positive (n : ℕ) (_hn : n < 35) (hj : j < 15) (p : Discs X Y j)
    (test : CertDown.Test D) (r : Fin 55)
    (hx : x ∈ X.interval) (hb : β ∈ Y.interval) (hv : v ∈ (positivePanel r).interval)
    (hX : 0 < X.n-1) (hY : 0 < Y.n-1)
    (leaf : AtLeaf t (localPt X x) (localPt Y β) A u w)
    (read : Read ok (X.n-1) (Y.n-1) T s t)
    (hs : Rounded X Y (M (box n)) 0 j T
      (convert3 (positivePanel r) X Y (samples (box n) D j r X Y))) :
    row (box n) j v x β + (if j = 0 then 1/2^28 else 0) ≤
      poly A (localPt (positivePanel r) v) u w j / 2^38 := by
  let W := convert3 (positivePanel r) X Y (samples (box n) D j r X Y)
  refine guarded_leaf hX hY hj (unit_mem hv) (unit_mem hx) (unit_mem hb) leaf (sound read)
    X Y _ 0 W W ?_ (fun _ _ _ _ _ _ => le_rfl) (upper hs).ok
  unfold W
  erw [convert3_eval (positivePanel r) X Y (samples (box n) D j r X Y) v x β rfl,zero_add]
  exact envelope_actual (box n) hj (resolved hj p) test r hx hb hv

theorem zero (n : ℕ) (hn : n < 35) (hj : j < 15) (p : Discs X Y j)
    (hx : x ∈ X.interval) (hb : β ∈ Y.interval)
    (hv : 0 ≤ v) (hu : v ≤ 1/2^30)
    (hX : 0 < X.n-1) (hY : 0 < Y.n-1)
    (leaf : AtLeaf t (localPt X x) (localPt Y β) A u w)
    (read : Read ok (X.n-1) (Y.n-1) T s t)
    (hs : Rounded X Y (M (box n)) (allowance (box n) j) j T
      (fun _ => convert2 X Y (fun i l => row (box n) j 0 (X.point i) (Y.point l)))) :
    row (box n) j v x β + (if j = 0 then 1/2^28 else 0) ≤ poly A (v*2^30) u w j / 2^38 := by
  let W := fun _ : ℕ => convert2 X Y (fun i l => row (box n) j 0 (X.point i) (Y.point l))
  have hv' : UnitPt (v*2^30) := ⟨by positivity,by linarith⟩
  refine guarded_leaf hX hY hj hv' (unit_mem hx) (unit_mem hb) leaf (sound read)
    X Y _ _ W W ?_ (fun _ _ _ _ _ _ => le_rfl) (upper hs).ok
  unfold W CertTree.fit
  rw [constant,convert2_eval]
  exact envelope_zero n hn hj (resolved hj p) hx hb hv hu
#print axioms positive
#print axioms zero
end CertStream
