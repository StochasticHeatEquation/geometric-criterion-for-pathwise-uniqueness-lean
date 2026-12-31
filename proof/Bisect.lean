import Mesh
open Unified.Theory07.Grid
namespace CertMesh
set_option maxRecDepth 16384
set_option maxHeartbeats 8700000
set_option exponentiation.threshold 512
def start (i : Fin 9) := flips[i.val]?.getD 0
def posIndex (i : Fin 9) : Fin 19 := ⟨10+i.val,by omega⟩
def negIndex (i : Fin 9) : Fin 19 := ⟨8-i.val,by omega⟩
def left (i : Fin 9) (k : ℕ) : ℤ :=
  (u (posIndex i)).lo / (2:ℤ)^k * 2^k
def trace (i : Fin 9) (k : ℕ) : Prop :=
  let a := left i (k+1)
  let m := a+2^k
  let b := a+2^(k+1)
  let l := left i k
  (l = a ∧ R a * R m < 0) ∨ (l = m ∧ R m * R b < 0)
instance (i : Fin 9) (k : ℕ) : Decidable (trace i k) := by unfold trace; dsimp only; infer_instance

theorem begin_end : ∀ i : Fin 9,
    left i 217 = mesh (start i) ∧ left i 217 + 2^217 = mesh (start i + 1) ∧
    left i 0 = (u (posIndex i)).lo ∧ left i 0 + 1 = (u (posIndex i)).hi ∧
    (u (negIndex i)).lo = -(u (posIndex i)).hi ∧
    (u (negIndex i)).hi = -(u (posIndex i)).lo := by decide +kernel

theorem steps : (List.range 217).all (fun k => decide (∀ i : Fin 9, trace i k)) = true := by
  decide +kernel

theorem bisection (i : Fin 9) (k : ℕ) (hk : k < 217) : trace i k :=
  (of_decide_eq_true (List.all_eq_true.mp steps k (List.mem_range.mpr hk))) i
#print axioms bisection
#print axioms begin_end
end CertMesh
