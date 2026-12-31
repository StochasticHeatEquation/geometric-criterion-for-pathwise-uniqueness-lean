import V19ThinTableA

noncomputable section
namespace V19Table
open Unified.Local19 SHEUnified.R1
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

/-- C is the 32 by 1710 cardinal matrix, W the 1710 by 247 array,
    U the remaining 475 by 247 weights and H the shifted functions.
    The four integer caps apply simultaneously to every early entry. -/
structure Factors where
  C : ℕ → ℕ → Grid
  W : ℕ → ℕ → Grid
  U : ℕ → ℕ → Grid
  H : ℕ → ℕ → ℕ → ℕ → Grid
  lagWidth : ℕ
  lagMag : ℕ
  redWidth : ℕ
  redMag : ℕ

namespace Factors
variable (f : Factors)
def earlyCenter (l j : ℕ) :=
  ((List.range 1710).map fun i => (f.C l i).lo*(f.W i j).lo).sum

def redRadius : ℤ :=
  1710*((f.lagWidth:ℤ)*f.redMag+(f.lagMag:ℤ)*f.redWidth)

def wInterval (l j : ℕ) :=
  if l < 32 then outward (f.earlyCenter l j) f.redRadius else f.U (l-32) j

def hMax (i : ℕ) (g : Grid → ℕ) :=
  peak 22 fun v => peak 20 fun k => peak 507 fun l => g (f.H i v k l)

def wMax (g : Grid → ℕ) :=
  peak 507 fun l => peak 247 fun j => g (f.wInterval l j)

def exactError (i : ℕ) : ℕ :=
  507*(f.hMax i spread*f.wMax magnitude + f.hMax i magnitude*f.wMax spread)

def centerTerms (i v k j : ℕ) : List ℤ :=
  (List.range 507).map (fun l => (f.H i v k l).lo * (f.wInterval l j).lo)

def Strict (D : TableArray ℤ) :=
  ∀ (i : Fin 55) (v : Fin 22) (x : Fin 13) (b : Fin 19) (k : Fin 20),
    let z := (f.centerTerms i v k (x.val*19+b.val)).sum
    let t := D i v x b k
    (z-t*2^398).natAbs + (f.exactError i : ℤ) < (2^398:ℤ)

structure Sources (L : Legendre19) : Prop where
  cBound : ∀ l < 32, ∀ p < 1710, permitted (f.C l p) f.lagWidth f.lagMag
  wBound : ∀ p < 1710, ∀ j < 247, permitted (f.W p j) f.redWidth f.redMag
  w : ∀ (x : Fin 13) (b : Fin 19) (p : SmallRow),
    (f.W (small p) (x.val*19+b.val)).contains
      (L.rule.smallWeight (globalX.point x) (globalBeta.point b) p)
  c : ∀ (l : Fin shiftedPanel.n) (p : SmallRow),
    (f.C l (small p)).contains (shiftedPanel.cardinal (L.rule.smallNode p) l)
  u : ∀ (x : Fin 13) (b : Fin 19) (p : LastRow),
    (f.U (late p) (x.val*19+b.val)).contains
      (L.rule.lastWeight (globalX.point x) (globalBeta.point b) p)
  h : ∀ (i : Fin 55) (v : Fin 22) (k : Fin 20) (p : JointRow),
    (f.H i v k (joint p)).contains
      (shifted (amplitudeNode i v) k (L.rule.jointNode p))

def pre : Limits := ⟨f.redWidth,f.lagWidth,f.redMag,f.lagMag⟩
def post (i : ℕ) : Limits :=
  ⟨f.wMax spread,f.hMax i spread,f.wMax magnitude,f.hMax i magnitude⟩

theorem pre_eq : f.pre.cost 1710 = f.redRadius := by
  unfold pre Limits.cost charge redRadius
  dsimp only
  push_cast
  ring

theorem post_eq (i : ℕ) : (f.post i).cost 507 = (f.exactError i:ℤ) := by
  unfold post Limits.cost charge exactError
  dsimp only
  push_cast
  ring

theorem first_eq (l : Fin shiftedPanel.n) (j : ℕ) :
    outward (center (fun p : SmallRow => f.W (small p) j)
      (fun p => f.C l (small p))) (f.pre.cost 1710) = f.wInterval l j := by
  rw [wInterval,ite_eq_left (show l.val < 32 from l.isLt),pre_eq,earlyCenter,center,
    ← small_sum (fun i => (f.C l i).lo*(f.W i j).lo)]
  exact congrArg (fun z => outward z f.redRadius)
    (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem last_eq (p : LastRow) (j : ℕ) :
    f.U (late p) j = f.wInterval (joint (.inr p)) j := by
  rw [wInterval,joint,ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem w_limits {l j : ℕ} (hl : l < 507) (hj : j < 247) :
    (f.wInterval l j).limits (f.wMax spread) (f.wMax magnitude) := by
  have h (g : Grid → ℕ) : g (f.wInterval l j) ≤ f.wMax g :=
    (le_peak hj (fun t => g (f.wInterval l t))).trans (le_peak hl (fun u => peak 247 fun t => g (f.wInterval u t)))
  exact max_limits (h _) (h _)

theorem h_limits (i : Fin 55) (v : Fin 22) (k : Fin 20) (p : JointRow) :
    (f.H i v k (joint p)).limits (f.hMax i spread) (f.hMax i magnitude) := by
  have h (g : Grid → ℕ) : g (f.H i v k (joint p)) ≤ f.hMax i g :=
    (le_peak (joint_lt p) (fun t => g (f.H i v k t))).trans
      ((le_peak k.isLt (fun j => peak 507 fun t => g (f.H i v j t))).trans (le_peak v.isLt (fun w => peak 20 fun j => peak 507 fun t => g (f.H i w j t))))
  exact max_limits (h _) (h _)

variable {f : Factors} {L : Legendre19}

def inputs (h : f.Sources L) (i : Fin 55) (v : Fin 22) (x : Fin 13)
    (b : Fin 19) (k : Fin 20) :
    L.rule.Inputs (globalX.point x) (globalBeta.point b) (amplitudeNode i v) k where
  W p := f.W (small p) (x.val*19+b.val)
  C l p := f.C l (small p)
  U p := f.U (late p) (x.val*19+b.val)
  F p := f.H i v k (joint p)
  pre := f.pre
  post := f.post i
  hW := h.w x b
  hC := h.c
  hU := h.u x b
  hF := h.h i v k
  lW p := limits_of_permitted (h.wBound (small p) (small_lt p) _ (by omega))
  lC l p := limits_of_permitted (h.cBound l l.isLt _ (small_lt p))
  lU p := by
    rw [f.last_eq p]
    exact f.w_limits (joint_lt (.inr p)) (by omega)
  lF := f.h_limits i v k
  lFirst l := by
    rw [f.first_eq]
    exact f.w_limits (Nat.lt_trans (show l.val < 32 from l.isLt) (by decide)) (by omega)

theorem left_eq (h : f.Sources L) (i : Fin 55) (v : Fin 22)
    (x : Fin 13) (b : Fin 19) (k : Fin 20) (p : JointRow) :
    (inputs h i v x b k).left p = f.wInterval (joint p) (x.val*19+b.val) := by
  cases p with
  | inl l => exact f.first_eq _ _
  | inr p => exact f.last_eq _ _

theorem center_eq (h : f.Sources L) (i : Fin 55) (v : Fin 22)
    (x : Fin 13) (b : Fin 19) (k : Fin 20) :
    center (inputs h i v x b k).left (inputs h i v x b k).F =
    (f.centerTerms i v k (x.val*19+b.val)).sum := by
  unfold center centerTerms
  rw [← joint_sum (fun l => (f.H i v k l).lo * (f.wInterval l (x.val*19+b.val)).lo)]
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [left_eq]
  exact mul_comm _ _

theorem matrix_pass {D : TableArray ℤ} (h : f.Sources L) (strict : f.Strict D) :
    MatrixPass D := by
  refine ⟨L.t,L.distinct,L.root,L.interior,?_⟩
  intro i v x b k
  refine ⟨inputs h i v x b k,?_⟩
  have g := strict i v x b k
  dsimp only at g
  rw [Int.natCast_natAbs,mul_comm (D i v x b k)] at g
  erw [← center_eq h i v x b k,← f.post_eq i] at g
  exact g

#print axioms first_eq
#print axioms post_eq
#print axioms center_eq
#print axioms matrix_pass
end Factors
end V19Table
