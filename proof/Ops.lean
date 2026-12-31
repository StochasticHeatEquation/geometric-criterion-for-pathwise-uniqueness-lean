import Matrix
import CosHorner
open Unified.Local19 Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
open SHEUnified.R1
noncomputable section
namespace CertOps
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

structure Encl (x : ℝ) where
  val : Interval
  mem : inside val x

variable {x β s v w : ℝ}

def affNode (a : Encl x) (h : Encl w) (t : Encl s) :
    Encl (x + w / 2 * (1+s)) := by
  have he := divInt_mem h.mem (by decide : (0:ℤ) < 2)
  rw [Int.cast_ofNat] at he
  exact ⟨_,add_mem a.mem (mul_mem he (add_mem one_mem t.mem))⟩

def affWeight (h : Encl w) (t : Encl s) : Encl (w / 2 * s) := by
  have he := divInt_mem h.mem (by decide : (0:ℤ) < 2)
  rw [Int.cast_ofNat] at he
  exact ⟨_,mul_mem he t.mem⟩

def two : Encl 2 := ⟨point 2,by simpa using point_mem 2⟩
def scale (a : Encl x) (b : Encl β) : Encl ((2-β)*x) :=
  ⟨_,mul_mem (sub_mem two.mem b.mem) a.mem⟩

def arg (d : Encl x) (t : Encl s) (hd : 0 < d.val.lo) :
    Encl (1-Real.exp (s*(-1/x))) :=
  ⟨_,sub_mem one_mem (Lanes.expI_mem (mul_mem t.mem (divide_mem (neg_mem one_mem) d.mem hd)))⟩

def kernel (a : Encl x) (b : Encl β) (t : Encl s)
    (hd : 0 < (scale a b).val.lo) (hp : 0 < (arg (scale a b) t hd).val.lo) :
    Encl (kernel0 x β s) :=
  ⟨_,sub_mem (Lanes.expI_mem (mul_mem (sub_mem (add_mem (scale a b).mem b.mem) one_mem)
    (Lanes.logI_mem (arg (scale a b) t hd).mem hp))) one_mem⟩

def den (a : Encl v) (t : Encl s) : Encl (1-v+v*Real.exp s) :=
  ⟨_,add_mem (sub_mem one_mem a.mem) (mul_mem a.mem (Lanes.expI_mem t.mem))⟩

def times (a b : Interval) : ℕ → Interval
  | 0 => a
  | n+1 => mul (times a b n) b

theorem times_mem {a b : Interval} (ha : inside a v) (hb : inside b s) (n : ℕ) :
    inside (times a b n) (v*s^n) := by
  induction n with
  | zero => simpa [times] using ha
  | succ n ih => rw [pow_succ,← mul_assoc]; exact mul_mem ih hb

def amplitude (a : Encl v) (t : Encl s) (i : Fin 20) (hp : 0 < (den a t).val.lo) :
    Encl (shifted v i s) := by
  have H := inv_mem (den a t).mem hp
  have h := times_mem (CertOrdinary.naturalPower_mem H 6)
    (mul_mem (sub_mem one_mem a.mem) H) (19-i.val)
  have ht := mul_mem (mul_mem h (CertOrdinary.naturalPower_mem
    (mul_mem (mul_mem a.mem (Lanes.expI_mem t.mem)) H) i.val))
    (point_mem (Nat.choose 19 i.val))
  rw [Int.cast_natCast] at ht
  rw [shifted_table]
  exact ⟨_, ht⟩

def weighted (a : Encl x) (b : Encl β) (t : Encl s) (u : Encl w)
    (hd : 0 < (scale a b).val.lo) (hp : 0 < (arg (scale a b) t hd).val.lo) :
    Encl (w*kernel0 x β s) :=
  ⟨_,mul_mem u.mem (kernel a b t hd hp).mem⟩

def asInput (g : Rule19) (x β v : ℝ) (i : Fin 20)
    (W : ∀ p, Encl (g.smallWeight x β p))
    (C : ∀ j p, Encl (shiftedPanel.cardinal (g.smallNode p) j))
    (U : ∀ p, Encl (g.lastWeight x β p))
    (F : ∀ p, Encl (shifted v i (g.jointNode p)))
    (ws cs ls fs : List Unified.Local19.Grid) : CertMatrix.Raw :=
  ⟨fun p => (W p).val,fun j p => (C j p).val,fun p => (U p).val,
    fun p => (F p).val,ws,cs,ls,fs⟩

theorem assembled (g : Rule19) (x β v : ℝ) (i : Fin 20)
    (W : ∀ p, Encl (g.smallWeight x β p))
    (C : ∀ j p, Encl (shiftedPanel.cardinal (g.smallNode p) j))
    (U : ∀ p, Encl (g.lastWeight x β p))
    (F : ∀ p, Encl (shifted v i (g.jointNode p)))
    (ws cs ls fs : List Unified.Local19.Grid) :
    (asInput g x β v i W C U F ws cs ls fs).Operands g x β v i :=
  ⟨fun p => (W p).mem,fun j p => (C j p).mem,fun p => (U p).mem,fun p => (F p).mem⟩
#print axioms affNode
#print axioms affWeight
#print axioms kernel
#print axioms times_mem
#print axioms amplitude
#print axioms weighted
#print axioms assembled
end CertOps

