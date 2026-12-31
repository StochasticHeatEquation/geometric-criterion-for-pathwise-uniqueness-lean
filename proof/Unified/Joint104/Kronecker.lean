import Unified.Joint104.CutProgram
import Unified.Joint104.Conversions

-- Kronecker
namespace Joint104.Literal.Cardinal
open Fixed
def rows (cols : List (List I)) :=
  (List.range cols.length).map fun i => cols.map fun col => atI col i

def product (a b : List (List I)) :=
  (rows a).flatMap fun s => (rows b).map fun t =>
    s.flatMap fun x => t.map fun y => mul x y

structure Operand where
  low : List (List Int)
  e : Int
  ma : Int
  deriving DecidableEq

def uncompressed (d : Cut.Data) : Operand := ⟨d.a, d.e, d.ma⟩
def unpack (d : Transform.Input) : Operand :=
  ⟨d.outputs.map (fun o => o.w.map (fun w => Int.ofNat w-2^240)), d.e, d.ma⟩
def reference (a b : List (List I)) : Operand :=
  let mat := product a b
  ⟨mat.map (fun row => row.map I.lo), (mat.map (fun r => width [r])).foldl max 0,
    Int.ofNat ((mat.map (fun r => magnitude [r])).foldl max 0)⟩
def expected (b : Box) := reference (computed (nodes b.nx)) (computed (nodes b.nb))
theorem operandEq {u v : Operand} (h : (u.low == v.low && u.e == v.e && u.ma == v.ma) = true) : u = v := by
  cases u; cases v; simp only [Bool.and_eq_true,beq_iff_eq] at h; obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h; rfl
end Joint104.Literal.Cardinal
