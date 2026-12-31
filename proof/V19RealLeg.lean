import V19RealC
import Mesh

noncomputable section
namespace V19Receipt
open Joint104 Joint104.Literal Joint104.Literal.Upstream
open Joint104.Literal.Fixed (I meshPoints)
open Unified.Local19 SHEUnified.R1 V19Table
open Old104Adapter Old104Semantic
open Unified.Theory07.Grid (inside Interval)
open Unified.Theory07.Grid.Fixed (divInt_mem add_mem mul_mem point_mem one_mem neg_mem)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 512
local notation "toGrid" => Old104Adapter.toI

def order19 (i : Fin 19) : Fin 19 :=
  if h : i.val < 9 then ⟨i.val+10,by omega⟩ else
  if i.val = 9 then 9 else ⟨18-i.val,by omega⟩

theorem order19_inj : Function.Injective order19 := by
  intro i j h
  apply Fin.ext
  have e := congrArg Fin.val h
  unfold order19 at e
  split_ifs at e <;> simp only [Fin.val_mk] at e <;> omega

def actualL : Legendre19 :=
  orderedRule (fun i => CertMesh.brackets.t (order19 i))
    (CertMesh.brackets.distinct.comp order19_inj)
    (fun i => (CertMesh.brackets.spec (order19 i)).2.1)
    (fun i => (CertMesh.brackets.spec (order19 i)).2.2)

def root (i : Fin 19) : I :=
  Fixed.abscissas[i.val]'(by rw [Fixed.checkedRule.1]; exact i.isLt)

theorem root_at (i : Fin 19) : toGrid (root i) = CertMesh.u (order19 i) := by
  fin_cases i <;> rfl

theorem root_mem (i : Fin 19) : inside (toGrid (root i)) (actualL.t i) := by
  rw [root_at]
  exact (CertMesh.brackets.spec (order19 i)).1

theorem approx_real (x : I) (n : ℕ) :
    toGrid (Fixed.approx x n).1 = CertRoot.P (toGrid x) n ∧
    toGrid (Fixed.approx x n).2 = CertRoot.P (toGrid x) (n+1) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    rw [Fixed.approx,CertRoot.P]
    dsimp only
    rw [divInt_eq,add_eq,mul_eq,mul_eq,neg_eq,mul_eq,ih.1,ih.2]
    have e₁ : 2*((n:ℤ)+2)-1 = ↑(2*n+3:ℕ) := by push_cast; ring
    have e₂ : (n:ℤ)+2-1 = ↑(n+1:ℕ) := by push_cast; ring
    rw [e₁,e₂]
    rfl

theorem legendre_eq (x : I) : toGrid (Fixed.weight x) = CertRoot.weight (toGrid x) := by
  unfold Fixed.weight Fixed.weightDen
  rw [divide_eq,mul_eq,add_eq,neg_eq,mul_eq,mul_eq,mul_eq,(approx_real x 17).2]
  rfl

theorem old_weight_mem (i : Fin 19) :
    inside (toGrid (Fixed.weight (root i))) (actualL.rule.w i) := by
  rw [legendre_eq,root_at]
  exact CertRoot.weight_mem (CertMesh.brackets.spec (order19 i)).1
    (CertMesh.brackets.positive (order19 i))

#print axioms root_mem
#print axioms old_weight_mem
end V19Receipt
